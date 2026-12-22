import GlTF.C.Proofs.T2Ranges
namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Glb
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem evCallIdxOk (loc : Locals) (m : Mem) (ro : Bool) (e0 e1 : Expr)
    (ix : Int32) (cnt : Nat) (hcnt : cnt < 4294967296)
    (he0 : EvE Gen.prog ⟨loc, m, ro⟩ e0 (.int IntTy.i32 (GlTF.wrap32 ix)))
    (he1 : EvE Gen.prog ⟨loc, m, ro⟩ e1 (.int IntTy.u32 cnt)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.call 18 [e0, e1])
      (.int IntTy.i32 (if GlTF.validIdx ix cnt then 1 else 0)) := by
  let vs : List Val := [.int IntTy.i32 (GlTF.wrap32 ix), .int IntTy.u32 cnt]
  have hfl0 : frameLocals Gen.tg3__idx_ok.params vs 0 =
      some (.int IntTy.i32 (GlTF.wrap32 ix)) := rfl
  have hfl1 : frameLocals Gen.tg3__idx_ok.params vs 1 =
      some (.int IntTy.u32 cnt) := rfl
  have hbody := idx_ok_correct
    (loc := frameLocals Gen.tg3__idx_ok.params vs) (m := m) (ro := true)
    ix cnt hcnt hfl0 hfl1
  exact EvE.call (f := 18) (args := [e0, e1]) (vs := vs)
    (fn := Gen.tg3__idx_ok) (s' := ⟨frameLocals Gen.tg3__idx_ok.params vs, m, true⟩)
    (EvArgs.cons he0 (EvArgs.cons he1 EvArgs.nil)) rfl rfl hbody

theorem evCallOptIdxOk (loc : Locals) (m : Mem) (ro : Bool) (e0 e1 : Expr)
    (ix : Int32) (cnt : Nat) (hcnt : cnt < 4294967296)
    (he0 : EvE Gen.prog ⟨loc, m, ro⟩ e0 (.int IntTy.i32 (GlTF.wrap32 ix)))
    (he1 : EvE Gen.prog ⟨loc, m, ro⟩ e1 (.int IntTy.u32 cnt)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.call 19 [e0, e1])
      (.int IntTy.i32 (if GlTF.validOptIdx ix cnt then 1 else 0)) := by
  let vs : List Val := [.int IntTy.i32 (GlTF.wrap32 ix), .int IntTy.u32 cnt]
  have hfl0 : frameLocals Gen.tg3__opt_idx_ok.params vs 0 =
      some (.int IntTy.i32 (GlTF.wrap32 ix)) := rfl
  have hfl1 : frameLocals Gen.tg3__opt_idx_ok.params vs 1 =
      some (.int IntTy.u32 cnt) := rfl
  have hbody := opt_idx_ok_correct
    (loc := frameLocals Gen.tg3__opt_idx_ok.params vs) (m := m) (ro := true)
    ix cnt hcnt hfl0 hfl1
  exact EvE.call (f := 19) (args := [e0, e1]) (vs := vs)
    (fn := Gen.tg3__opt_idx_ok) (s' := ⟨frameLocals Gen.tg3__opt_idx_ok.params vs, m, true⟩)
    (EvArgs.cons he0 (EvArgs.cons he1 EvArgs.nil)) rfl rfl hbody

def okRange (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | r + 1, i => f i && okRange f r (i + 1)

theorem okRange_all_from {α : Type} (vals : List α) (chk : α → Bool) :
    ∀ (f : Nat → Bool) (start : Nat),
      (∀ i (hi : i < vals.length), f (start + i) = chk vals[i]) →
      okRange f vals.length start = vals.all chk := by
  induction vals with
  | nil =>
    intro f start hf
    simp [okRange]
  | cons a tl ih =>
    intro f start hf
    have h0 : f start = chk a := by
      have h := hf 0 (by simp)
      simpa using h
    have htl : okRange f tl.length (start + 1) = tl.all chk := by
      apply ih
      intro i hi
      have h := hf (i + 1) (by simp [hi])
      have hs : start + (i + 1) = (start + 1) + i := by omega
      simpa [hs] using h
    simp [okRange, h0, htl]

theorem okRange_all {α : Type} (vals : List α) (chk : α → Bool) (f : Nat → Bool)
    (hf : ∀ i (hi : i < vals.length), f i = chk vals[i]) :
    okRange f vals.length 0 = vals.all chk := by
  have h := okRange_all_from vals chk f 0 (fun i hi => by simpa using hf i hi)
  simpa using h

theorem okRange_all2 {α : Type} (vals1 vals2 : List α)
    (chk1 chk2 : α → Bool) (f : Nat → Bool)
    (hlen : vals1.length = vals2.length)
    (hf : ∀ i (hi : i < vals1.length),
      f i = (chk1 vals1[i] && chk2 (vals2[i]'(by omega)))) :
    okRange f vals1.length 0 = (vals1.all chk1 && vals2.all chk2) := by
  have main : ∀ (l1 l2 : List α) (f : Nat → Bool) (start : Nat),
      l1.length = l2.length →
      (∀ i (hi : i < l1.length) (hi2 : i < l2.length),
        f (start + i) = (chk1 l1[i] && chk2 l2[i])) →
      okRange f l1.length start = (l1.all chk1 && l2.all chk2) := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 f start hlen hf
      cases l2 <;> simp_all [okRange]
    | cons a as ih =>
      intro l2 f start hlen hf
      cases l2 with
      | nil => simp at hlen
      | cons b bs =>
        have hb0 : 0 < (b :: bs).length := by simp
        have hf0 : f start = (chk1 a && chk2 b) := by
          have h := hf 0 (by simp) hb0
          simpa using h
        have hlen' : as.length = bs.length := by simp at hlen; omega
        have htail : okRange f as.length (start + 1) =
            (as.all chk1 && bs.all chk2) := by
          apply ih bs f (start + 1) hlen'
          intro i hi hi2
          have h := hf (i + 1) (by simp; omega) (by simp; omega)
          have heq : start + (i + 1) = (start + 1) + i := by omega
          rw [heq] at h
          simpa using h
        have hrec : okRange f (a :: as).length start =
            (f start && okRange f as.length (start + 1)) := by
          show okRange f (as.length + 1) start =
            (f start && okRange f as.length (start + 1))
          simp [okRange]
        rw [hrec, hf0, htail]
        simp [List.all_cons, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
  simpa using main vals1 vals2 f 0 hlen
    (fun i hi hi2 => by simpa using hf i hi)

theorem loop_exs_gen
    (p : Prog) (n : Nat) (cond : Expr) (body step : Stmt)
    (okAt : Nat → Bool) (Inv : Nat → State → Prop) (Keep : State → Prop)
    (hcond : ∀ i st, i ≤ n → Inv i st →
      EvE p st cond (boolVal (decide (i < n))))
    (hok : ∀ i st, i < n → Inv i st → okAt i = true →
      ∃ stB stS, ExS p st body Outcome.normal stB ∧
        ExS p stB step Outcome.normal stS ∧ Inv (i + 1) stS)
    (hfail : ∀ i st, i < n → Inv i st → okAt i = false →
      ∃ stF, ExS p st body (Outcome.ret (some (.int IntTy.i32 0))) stF ∧ Keep stF)
    (hkeep : ∀ i st, Inv i st → Keep st) :
    ∀ (start : Nat) (st : State), start ≤ n → Inv start st →
      ∃ st', ExS p st (.loop (.ite cond body .brk) step)
        (if okRange okAt (n - start) start then .normal
         else .ret (some (.int IntTy.i32 0))) st' ∧ Keep st' := by
  let aux : ∀ r start st, n - start = r → start ≤ n → Inv start st →
      ∃ st', ExS p st (.loop (.ite cond body .brk) step)
        (if okRange okAt (n - start) start then .normal
         else .ret (some (.int IntTy.i32 0))) st' ∧ Keep st' := by
    intro r
    induction r with
    | zero =>
      intro start st hr hle hInv
      have hc := hcond start st (by omega) hInv
      have hfalse : decide (start < n) = false := by
        have hs : start = n := by omega
        rw [hs]; simp
      have htr : truthy (boolVal (decide (start < n))) = .ok false := by
        simp [truthy_boolVal, hfalse]
      have hite : ExS p st (.ite cond body .brk) .brk st :=
        ExS.ite (a := body) (b := .brk) (bc := false) hc htr ExS.brk
      have hloop := ExS.loop_brk (body := .ite cond body .brk) (step := step) hite
      have hR : okRange okAt (n - start) start = true := by
        rw [hr]; simp [okRange]
      refine ⟨st, ?_, hkeep start st hInv⟩
      simpa [hR] using hloop
    | succ r ih =>
      intro start st hr hle hInv
      have hilt : start < n := by omega
      have hc := hcond start st (by omega) hInv
      have htrT : truthy (boolVal (decide (start < n))) = .ok true := by
        simp [truthy_boolVal, decide_eq_true_eq.mpr hilt]
      have hnr : n - start = r + 1 := hr
      by_cases hOk : okAt start = true
      · obtain ⟨stB, stS, hb, hs, hInvS⟩ := hok start st hilt hInv hOk
        have hite : ExS p st (.ite cond body .brk) .normal stB :=
          ExS.ite (a := body) (b := .brk) (bc := true) hc htrT hb
        have hsub : n - (start + 1) = r := by omega
        obtain ⟨st', hrec, hkeep'⟩ := ih (start + 1) stS hsub (by omega) hInvS
        have hloop := ExS.loop_next (body := .ite cond body .brk) (step := step)
          hite (Or.inl rfl) hs hrec
        have hOkR : okRange okAt (n - start) start =
            okRange okAt (n - (start + 1)) (start + 1) := by
          rw [hnr, hsub]; simp [okRange, hOk]
        have hOut : (if okRange okAt (n - start) start then (Outcome.normal : Outcome)
            else Outcome.ret (some (.int IntTy.i32 0))) =
            (if okRange okAt (n - (start + 1)) (start + 1) then (Outcome.normal : Outcome)
            else Outcome.ret (some (.int IntTy.i32 0))) := by
          rw [hOkR]
        refine ⟨st', ?_, hkeep'⟩
        rw [hOut]
        exact hloop
      · have hOkF : okAt start = false := Bool.eq_false_iff.mpr hOk
        obtain ⟨stF, hb, hkeepF⟩ := hfail start st hilt hInv hOkF
        have hite : ExS p st (.ite cond body .brk)
            (.ret (some (.int IntTy.i32 0))) stF :=
          ExS.ite (a := body) (b := .brk) (bc := true) hc htrT hb
        have hloop := ExS.loop_ret (body := .ite cond body .brk) (step := step)
          (v := some (.int IntTy.i32 0)) hite
        have hOkR : okRange okAt (n - start) start = false := by
          rw [hnr]; simp [okRange, hOkF]
        refine ⟨stF, ?_, hkeepF⟩
        simpa [hOkR] using hloop
  exact fun start st hle hInv => aux (n - start) start st rfl hle hInv

def incStmt (c : Nat) : Stmt :=
  (.set c (.cast IntTy.u32 (.bin .add (some IntTy.u32)
    (.cast IntTy.u32 (.var c)) (.const (.int IntTy.u32 1)))))

theorem incStep_exs (c : Nat) (loc : Locals) (m : Mem) (ro : Bool) (i : Nat)
    (hi32 : i < 4294967296) (hnext : i + 1 < 4294967296)
    (hc : loc c = some (.int IntTy.u32 i)) :
    ExS Gen.prog ⟨loc, m, ro⟩ (incStmt c) .normal
      ⟨loc.upd c (.int IntTy.u32 (i + 1)), m, ro⟩ := by
  have hcast1 : EvE Gen.prog ⟨loc, m, ro⟩ (.cast IntTy.u32 (.var c))
      (.int IntTy.u32 i) :=
    EvE.cast (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := c) hc)
      (evalCast_u32_u32_of_lt i hi32)
  have hadd : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .add (some IntTy.u32) (.cast IntTy.u32 (.var c))
        (.const (.int IntTy.u32 1)))
      (.int IntTy.u32 (i + 1)) :=
    EvE.bin hcast1 (EvE.const _)
      (evalBin_add_u32 i 1 hi32 (by decide) hnext)
  have hcast2 : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u32 (.bin .add (some IntTy.u32) (.cast IntTy.u32 (.var c))
        (.const (.int IntTy.u32 1))))
      (.int IntTy.u32 (i + 1)) :=
    EvE.cast hadd (evalCast_u32_u32_of_lt (i + 1) hnext)
  exact ExS.set (i := c) (v := .int IntTy.u32 (i + 1)) hcast2

theorem evLoadI32IndexField (loc : Locals) (m : Mem) (ro : Bool)
    (base : Expr) (bf bq stride foff off j v : Nat) (blk : Block)
    (hb : EvE Gen.prog ⟨loc, m, ro⟩ base (.ptr bf bq))
    (hj : loc j = some (.int IntTy.u32 off))
    (hm : m bf = some blk)
    (hbnd : bq + off * stride + foff + 4 ≤ blk.length)
    (hv : v < 4294967296)
    (he : List.take 4 (List.drop (bq + off * stride + foff) blk) = encodeLE 4 v) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.load (.int IntTy.i32) (.field (.index base (.var j) stride) foff))
      (.int IntTy.i32 v) := by
  have hidx : EvE Gen.prog ⟨loc, m, ro⟩ (.index base (.var j) stride)
      (.ptr bf (bq + off * stride)) :=
    evIndexPtrVar loc m ro j bf bq off blk base stride hb hj
      (by omega) hm
  have hf : EvE Gen.prog ⟨loc, m, ro⟩
      (.field (.index base (.var j) stride) foff)
      (.ptr bf (bq + off * stride + foff)) := by
    refine EvE.field hidx ?_
    simp [ptrAddN, hm, show bq + off * stride + foff ≤ blk.length by omega]
  exact evLoadIntAt loc m ro _ bf (bq + off * stride + foff) blk IntTy.i32 4 v
    hf rfl hm hbnd hv he

theorem evLoadU32IndexField (loc : Locals) (m : Mem) (ro : Bool)
    (base : Expr) (bf bq stride foff off j v : Nat) (blk : Block)
    (hb : EvE Gen.prog ⟨loc, m, ro⟩ base (.ptr bf bq))
    (hj : loc j = some (.int IntTy.u32 off))
    (hm : m bf = some blk)
    (hbnd : bq + off * stride + foff + 4 ≤ blk.length)
    (hv : v < 4294967296)
    (he : List.take 4 (List.drop (bq + off * stride + foff) blk) = encodeLE 4 v) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.load (.int IntTy.u32) (.field (.index base (.var j) stride) foff))
      (.int IntTy.u32 v) := by
  have hidx : EvE Gen.prog ⟨loc, m, ro⟩ (.index base (.var j) stride)
      (.ptr bf (bq + off * stride)) :=
    evIndexPtrVar loc m ro j bf bq off blk base stride hb hj
      (by omega) hm
  have hf : EvE Gen.prog ⟨loc, m, ro⟩
      (.field (.index base (.var j) stride) foff)
      (.ptr bf (bq + off * stride + foff)) := by
    refine EvE.field hidx ?_
    simp [ptrAddN, hm, show bq + off * stride + foff ≤ blk.length by omega]
  exact evLoadIntAt loc m ro _ bf (bq + off * stride + foff) blk IntTy.u32 4 v
    hf rfl hm hbnd hv he

theorem indices_loop0_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block) (bvbase : Loc) (bvblk : Block) (mo : Model)
    (h0 : loc 0 = some (.ptr mp mq)) (h1 : loc 1 = some (.int IntTy.u32 0))
    (hm : m mp = some mblk) (hmblk : mq + 68 ≤ mblk.length)
    (hbvptr : 0 < mo.bufferViews.length → List.take 8 (List.drop (mq + 56) mblk) =
      encodeLE 8 (ptrPack (.ptr bvbase.b bvbase.o)))
    (hbvbase : bvbase.Ok)
    (hbvcount : List.take 4 (List.drop (mq + 64) mblk) =
      encodeLE 4 mo.bufferViews.length)
    (hvlen32 : mo.bufferViews.length < 4294967296)
    (hbufcount : List.take 4 (List.drop (mq + 48) mblk) =
      encodeLE 4 mo.buffers.length)
    (hbuflen32 : mo.buffers.length < 4294967296)
    (hbvs : BVArrayAt m bvbase bvblk mo.bufferViews) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop0
      (if mo.bufferViews.all (fun bv => GlTF.validIdx bv.buffer mo.buffers.length) then .normal
       else .ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 0 = loc 0 := by
  let cond : Expr := .bin .lt (some IntTy.u32) (.var 1)
    (.load (.int IntTy.u32) (.field (.var 0) 64))
  let okAt : Nat → Bool := fun i =>
    match mo.bufferViews[i]? with
    | some bv => GlTF.validIdx bv.buffer mo.buffers.length
    | none => true
  let Inv : Nat → State → Prop := fun i st =>
    st.mem = m ∧ st.locals 0 = some (.ptr mp mq) ∧
      st.locals 1 = some (.int IntTy.u32 i)
  let Keep : State → Prop := fun st =>
    st.mem = m ∧ st.locals 0 = some (.ptr mp mq)
  have hcond : ∀ i st, i ≤ mo.bufferViews.length → Inv i st →
      EvE Gen.prog st cond (boolVal (decide (i < mo.bufferViews.length))) := by
    intro i st hle hInv
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1⟩
    dsimp at hmm hlc0 hlc1
    subst mm
    have hcnt : EvE Gen.prog ⟨lc, m, rr⟩
        (.load (.int IntTy.u32) (.field (.var 0) 64))
        (.int IntTy.u32 mo.bufferViews.length) :=
      evFieldU32 lc m rr 0 mp mq mblk hlc0 hm 64 mo.bufferViews.length
        (by omega) hvlen32 hbvcount
    have hlt : EvE Gen.prog ⟨lc, m, rr⟩ cond
        (boolVal (decide (i < mo.bufferViews.length))) :=
      EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 1) hlc1) hcnt
        (evalBin_lt_u32 i mo.bufferViews.length (by omega) hvlen32)
    exact hlt
  have hok : ∀ i st, i < mo.bufferViews.length → Inv i st → okAt i = true →
      ∃ stB stS, ExS Gen.prog st
          (.ite (.un .lnot IntTy.i32 (.call 18 [
            (.load (.int IntTy.i32)
              (.field (.index (.load .ptr (.field (.var 0) 56)) (.var 1) 128) 16)),
            (.load (.int IntTy.u32) (.field (.var 0) 48))]))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip) .normal stB ∧
        ExS Gen.prog stB (incStmt 1) .normal stS ∧ Inv (i + 1) stS := by
    intro i st hilt hInv hOk
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1⟩
    dsimp at hmm hlc0 hlc1
    subst mm
    let bv : BufferView := mo.bufferViews[i]'hilt
    have hOkB : okAt i = true := hOk
    have hokV : GlTF.validIdx bv.buffer mo.buffers.length = true := by
      simpa [okAt, List.getElem?_eq_getElem hilt, bv] using hOkB
    have hbase : EvE Gen.prog ⟨lc, m, rr⟩
        (.load .ptr (.field (.var 0) 56)) (.ptr bvbase.b bvbase.o) :=
      evLoadPtrQ lc m rr 0 mp mq mblk hlc0 hm 56 bvbase (by omega) hbvbase (hbvptr (by omega))
    have hfield : EvE Gen.prog ⟨lc, m, rr⟩
        (.load (.int IntTy.i32)
          (.field (.index (.load .ptr (.field (.var 0) 56)) (.var 1) 128) 16))
        (.int IntTy.i32 (GlTF.wrap32 bv.buffer)) := by
      have hb := hbvs.hbuf i hilt
      exact evLoadI32IndexField lc m rr
        (.load .ptr (.field (.var 0) 56)) bvbase.b bvbase.o 128 16 i 1
        (GlTF.wrap32 bv.buffer) bvblk hbase hlc1 hbvs.hm
        (by have := hbvs.hbnd i hilt; omega) (t3_w32 bv.buffer) (by simpa [bv] using hb)
    have hbcnt : EvE Gen.prog ⟨lc, m, rr⟩
        (.load (.int IntTy.u32) (.field (.var 0) 48))
        (.int IntTy.u32 mo.buffers.length) :=
      evFieldU32 lc m rr 0 mp mq mblk hlc0 hm 48 mo.buffers.length
        (by omega) hbuflen32 hbufcount
    have hcall := evCallIdxOk lc m rr _ _ bv.buffer mo.buffers.length hbuflen32
      hfield hbcnt
    have hcallT : EvE Gen.prog ⟨lc, m, rr⟩
        (.call 18 [
          (.load (.int IntTy.i32)
            (.field (.index (.load .ptr (.field (.var 0) 56)) (.var 1) 128) 16)),
          (.load (.int IntTy.u32) (.field (.var 0) 48))])
        (.int IntTy.i32 (if GlTF.validIdx bv.buffer mo.buffers.length then 1 else 0)) := hcall
    have hlnot := evLnotBool lc m rr _ _ (by simpa [boolVal] using hcallT)
    have htr : truthy (boolVal (!(GlTF.validIdx bv.buffer mo.buffers.length))) =
        .ok false := by
      simp [truthy_boolVal, hokV]
    have hite : ExS Gen.prog ⟨lc, m, rr⟩
        (.ite (.un .lnot IntTy.i32 (.call 18 [
          (.load (.int IntTy.i32)
            (.field (.index (.load .ptr (.field (.var 0) 56)) (.var 1) 128) 16)),
          (.load (.int IntTy.u32) (.field (.var 0) 48))]))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip) .normal ⟨lc, m, rr⟩ :=
      ExS.ite (a := _) (b := .skip) (bc := false) hlnot htr ExS.skip
    have hstep := incStep_exs 1 lc m rr i (by omega) (by omega) hlc1
    refine ⟨⟨lc, m, rr⟩, ⟨lc.upd 1 (.int IntTy.u32 (i + 1)), m, rr⟩, hite, hstep, ?_⟩
    refine ⟨rfl, ?_, ?_⟩
    · show (lc.upd 1 (.int IntTy.u32 (i + 1))) 0 = some (.ptr mp mq)
      rw [show (lc.upd 1 (.int IntTy.u32 (i + 1))) 0 = lc 0 from by simp [Locals.upd]]
      exact hlc0
    · simp [Locals.upd]
  have hfail : ∀ i st, i < mo.bufferViews.length → Inv i st → okAt i = false →
      ∃ stF, ExS Gen.prog st
        (.ite (.un .lnot IntTy.i32 (.call 18 [
          (.load (.int IntTy.i32)
            (.field (.index (.load .ptr (.field (.var 0) 56)) (.var 1) 128) 16)),
          (.load (.int IntTy.u32) (.field (.var 0) 48))]))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        (.ret (some (.int IntTy.i32 0))) stF ∧ Keep stF := by
    intro i st hilt hInv hOkF
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1⟩
    dsimp at hmm hlc0 hlc1
    subst mm
    let bv : BufferView := mo.bufferViews[i]'hilt
    have hokF : GlTF.validIdx bv.buffer mo.buffers.length = false := by
      simpa [okAt, List.getElem?_eq_getElem hilt, bv] using hOkF
    have hbase : EvE Gen.prog ⟨lc, m, rr⟩
        (.load .ptr (.field (.var 0) 56)) (.ptr bvbase.b bvbase.o) :=
      evLoadPtrQ lc m rr 0 mp mq mblk hlc0 hm 56 bvbase (by omega) hbvbase (hbvptr (by omega))
    have hfield : EvE Gen.prog ⟨lc, m, rr⟩
        (.load (.int IntTy.i32)
          (.field (.index (.load .ptr (.field (.var 0) 56)) (.var 1) 128) 16))
        (.int IntTy.i32 (GlTF.wrap32 bv.buffer)) := by
      have hb := hbvs.hbuf i hilt
      exact evLoadI32IndexField lc m rr
        (.load .ptr (.field (.var 0) 56)) bvbase.b bvbase.o 128 16 i 1
        (GlTF.wrap32 bv.buffer) bvblk hbase hlc1 hbvs.hm
        (by have := hbvs.hbnd i hilt; omega) (t3_w32 bv.buffer) (by simpa [bv] using hb)
    have hbcnt : EvE Gen.prog ⟨lc, m, rr⟩
        (.load (.int IntTy.u32) (.field (.var 0) 48))
        (.int IntTy.u32 mo.buffers.length) :=
      evFieldU32 lc m rr 0 mp mq mblk hlc0 hm 48 mo.buffers.length
        (by omega) hbuflen32 hbufcount
    have hcall := evCallIdxOk lc m rr _ _ bv.buffer mo.buffers.length hbuflen32
      hfield hbcnt
    have hcallF : EvE Gen.prog ⟨lc, m, rr⟩
        (.call 18 [
          (.load (.int IntTy.i32)
            (.field (.index (.load .ptr (.field (.var 0) 56)) (.var 1) 128) 16)),
          (.load (.int IntTy.u32) (.field (.var 0) 48))])
        (.int IntTy.i32 (if GlTF.validIdx bv.buffer mo.buffers.length then 1 else 0)) := hcall
    have hlnot := evLnotBool lc m rr _ _ (by simpa [boolVal] using hcallF)
    have htr : truthy (boolVal (!(GlTF.validIdx bv.buffer mo.buffers.length))) =
        .ok true := by
      simp [truthy_boolVal, hokF]
    have hite : ExS Gen.prog ⟨lc, m, rr⟩
        (.ite (.un .lnot IntTy.i32 (.call 18 [
          (.load (.int IntTy.i32)
            (.field (.index (.load .ptr (.field (.var 0) 56)) (.var 1) 128) 16)),
          (.load (.int IntTy.u32) (.field (.var 0) 48))]))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        (.ret (some (.int IntTy.i32 0))) ⟨lc, m, rr⟩ :=
      ExS.ite (a := _) (b := .skip) (bc := true) hlnot htr
        (ExS.ret (EvE.const (v := .int IntTy.i32 0)))
    exact ⟨⟨lc, m, rr⟩, hite, rfl, hlc0⟩
  have hkeep : ∀ i st, Inv i st → Keep st := by
    intro i st hInv
    exact ⟨hInv.1, hInv.2.1⟩
  have hloop := loop_exs_gen Gen.prog mo.bufferViews.length cond
    (.ite (.un .lnot IntTy.i32 (.call 18 [
      (.load (.int IntTy.i32)
        (.field (.index (.load .ptr (.field (.var 0) 56)) (.var 1) 128) 16)),
      (.load (.int IntTy.u32) (.field (.var 0) 48))]))
      (.ret (some (.const (.int IntTy.i32 0)))) .skip)
    (incStmt 1) okAt Inv Keep hcond hok hfail hkeep
    0 ⟨loc, m, ro⟩ (by omega) ⟨rfl, h0, h1⟩
  obtain ⟨st', hL, hKeep⟩ := hloop
  have hrange : okRange okAt mo.bufferViews.length 0 =
      mo.bufferViews.all (fun bv => GlTF.validIdx bv.buffer mo.buffers.length) := by
    apply okRange_all
    intro i hi
    simp [okAt, List.getElem?_eq_getElem hi]
  refine ⟨st', ?_, hKeep.1, ?_⟩
  · have hloopBody : Gen.tg3__indices_ok_loop0 =
        .loop (.ite cond
          (.ite (.un .lnot IntTy.i32 (.call 18 [
            (.load (.int IntTy.i32)
              (.field (.index (.load .ptr (.field (.var 0) 56)) (.var 1) 128) 16)),
            (.load (.int IntTy.u32) (.field (.var 0) 48))]))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          .brk) (incStmt 1) := by
      dsimp [incStmt]; rfl
    rw [hloopBody]
    simpa [hrange] using hL
  · have := hKeep.2
    exact this.trans h0.symm

def accessorIdxOk (a : Accessor) (nBV : Nat) : Bool :=
  GlTF.validOptIdx a.bufferView nBV &&
  (a.sparse.isSparse == 0 ||
    (GlTF.validIdx a.sparse.indices.bufferView nBV &&
      GlTF.validIdx a.sparse.values.bufferView nBV))

def indices_loop1Rest : Stmt :=
  (.seq
    (.ite (.un .lnot IntTy.i32 (.call 19 [
      (.load (.int IntTy.i32) (.field (.var 7) 16)), (.var 4)]))
      (.ret (some (.const (.int IntTy.i32 0)))) .skip)
    (.ite (.load (.int IntTy.i32) (.field (.field (.var 7) 88) 4))
      (.seq
        (.ite (.un .lnot IntTy.i32 (.call 18 [
          (.load (.int IntTy.i32) (.field (.field (.field (.var 7) 88) 8) 8)), (.var 4)]))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        (.ite (.un .lnot IntTy.i32 (.call 18 [
          (.load (.int IntTy.i32) (.field (.field (.field (.var 7) 88) 96) 0)), (.var 4)]))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip))
      .skip))

theorem indices_loop1Rest_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (ap aq : Nat) (ablk : Block) (a : Accessor) (nBV : Nat)
    (h7 : loc 7 = some (.ptr ap aq))
    (h4 : loc 4 = some (.int IntTy.u32 nBV))
    (hnbv : nBV < 4294967296)
    (hm : m ap = some ablk) (haend : aq + 200 ≤ ablk.length)
    (hbufview : List.take 4 (List.drop (aq + 16) ablk) =
      encodeLE 4 (GlTF.wrap32 a.bufferView))
    (hsis : List.take 4 (List.drop (aq + 92) ablk) =
      encodeLE 4 (GlTF.wrap32 a.sparse.isSparse))
    (hibv : List.take 4 (List.drop (aq + 104) ablk) =
      encodeLE 4 (GlTF.wrap32 a.sparse.indices.bufferView))
    (hvbv : List.take 4 (List.drop (aq + 184) ablk) =
      encodeLE 4 (GlTF.wrap32 a.sparse.values.bufferView)) :
    ExS Gen.prog ⟨loc, m, ro⟩ indices_loop1Rest
      (if accessorIdxOk a nBV then Outcome.normal
       else Outcome.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ := by
  have hlim : EvE Gen.prog ⟨loc, m, ro⟩ (.var 4) (.int IntTy.u32 nBV) :=
    EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 4) h4
  have hoptLoad : EvE Gen.prog ⟨loc, m, ro⟩
      (.load (.int IntTy.i32) (.field (.var 7) 16))
      (.int IntTy.i32 (GlTF.wrap32 a.bufferView)) :=
    evFieldI32 loc m ro 7 ap aq ablk h7 hm 16 (GlTF.wrap32 a.bufferView)
      (by omega) (t3_w32 a.bufferView) hbufview
  have hcallOpt := evCallOptIdxOk loc m ro _ _ a.bufferView nBV hnbv
    hoptLoad hlim
  have hcallOpt' : EvE Gen.prog ⟨loc, m, ro⟩
      (.call 19 [(.load (.int IntTy.i32) (.field (.var 7) 16)), (.var 4)])
      (.int IntTy.i32 (if GlTF.validOptIdx a.bufferView nBV then 1 else 0)) := hcallOpt
  have hlnotOpt := evLnotBool loc m ro _ _ (by simpa [boolVal] using hcallOpt')
  let firstIte : Stmt :=
    (.ite (.un .lnot IntTy.i32 (.call 19 [
      (.load (.int IntTy.i32) (.field (.var 7) 16)), (.var 4)]))
      (.ret (some (.const (.int IntTy.i32 0)))) .skip)
  let idxIte : Stmt :=
    (.ite (.un .lnot IntTy.i32 (.call 18 [
      (.load (.int IntTy.i32) (.field (.field (.field (.var 7) 88) 8) 8)), (.var 4)]))
      (.ret (some (.const (.int IntTy.i32 0)))) .skip)
  let valIte : Stmt :=
    (.ite (.un .lnot IntTy.i32 (.call 18 [
      (.load (.int IntTy.i32) (.field (.field (.field (.var 7) 88) 96) 0)), (.var 4)]))
      (.ret (some (.const (.int IntTy.i32 0)))) .skip)
  let innerStmt : Stmt := .seq idxIte valIte
  let secondIte : Stmt :=
    (.ite (.load (.int IntTy.i32) (.field (.field (.var 7) 88) 4))
      innerStmt .skip)
  have hFinal : ∀ (out : Outcome),
      ExS Gen.prog ⟨loc, m, ro⟩ (.seq firstIte secondIte) out ⟨loc, m, ro⟩ →
      out = (if accessorIdxOk a nBV then Outcome.normal
             else Outcome.ret (some (.int IntTy.i32 0))) →
      ExS Gen.prog ⟨loc, m, ro⟩ indices_loop1Rest
        (if accessorIdxOk a nBV then Outcome.normal
         else Outcome.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ := by
    intro out h o
    rw [← o]
    simpa [indices_loop1Rest, firstIte, secondIte, innerStmt, idxIte, valIte] using h
  by_cases hfirst : GlTF.validOptIdx a.bufferView nBV = true
  · have htr : truthy (boolVal (!(GlTF.validOptIdx a.bufferView nBV))) =
        .ok false := by simp [truthy_boolVal, hfirst]
    have hskip1 : ExS Gen.prog ⟨loc, m, ro⟩ firstIte .normal ⟨loc, m, ro⟩ :=
      ExS.ite (a := _) (b := .skip) (bc := false) hlnotOpt htr ExS.skip
    have hspLoad : EvE Gen.prog ⟨loc, m, ro⟩
        (.load (.int IntTy.i32) (.field (.field (.var 7) 88) 4))
        (.int IntTy.i32 (GlTF.wrap32 a.sparse.isSparse)) :=
      evField2Load loc m ro 7 ap aq ablk h7 hm 88 4 IntTy.i32 4
        (GlTF.wrap32 a.sparse.isSparse) rfl
        (by omega) (t3_w32 a.sparse.isSparse) hsis
    by_cases his0 : a.sparse.isSparse = 0
    · have hwz : GlTF.wrap32 a.sparse.isSparse = 0 :=
        (wrap32_eq_zero_iff _).mpr his0
      have htrSp : truthy (.int IntTy.i32 (GlTF.wrap32 a.sparse.isSparse)) =
          .ok false := by
        show Res.ok (GlTF.wrap32 a.sparse.isSparse != 0) = .ok false
        simp [hwz]
      have hskip2 : ExS Gen.prog ⟨loc, m, ro⟩ secondIte .normal ⟨loc, m, ro⟩ :=
        ExS.ite (a := innerStmt) (b := .skip) (bc := false) hspLoad htrSp ExS.skip
      have hwhole : ExS Gen.prog ⟨loc, m, ro⟩
          (.seq firstIte secondIte) .normal ⟨loc, m, ro⟩ :=
        ExS.seq hskip1 hskip2
      have hspec : accessorIdxOk a nBV = true := by
        simp [accessorIdxOk, hfirst, his0]
      exact hFinal .normal hwhole (by simp [hspec])
    · have hwne : (GlTF.wrap32 a.sparse.isSparse != 0) = true := by
        have hne : GlTF.wrap32 a.sparse.isSparse ≠ 0 := by
          intro h; exact his0 ((wrap32_eq_zero_iff _).mp h)
        simp [hne]
      have htrSp : truthy (.int IntTy.i32 (GlTF.wrap32 a.sparse.isSparse)) =
          .ok true := by
        show Res.ok (GlTF.wrap32 a.sparse.isSparse != 0) = .ok true
        simp [hwne]
      have hidxLoad : EvE Gen.prog ⟨loc, m, ro⟩
          (.load (.int IntTy.i32) (.field (.field (.field (.var 7) 88) 8) 8))
          (.int IntTy.i32 (GlTF.wrap32 a.sparse.indices.bufferView)) :=
        evField3Load loc m ro 7 ap aq ablk h7 hm 88 8 8 IntTy.i32 4
          (GlTF.wrap32 a.sparse.indices.bufferView) rfl
          (by omega) (t3_w32 a.sparse.indices.bufferView)
          (by rw [show aq + 88 + 8 + 8 = aq + 104 by omega]; exact hibv)
      have hcallIdx := evCallIdxOk loc m ro _ _ a.sparse.indices.bufferView nBV hnbv
        hidxLoad hlim
      have hcallIdx' : EvE Gen.prog ⟨loc, m, ro⟩
          (.call 18 [(.load (.int IntTy.i32)
            (.field (.field (.field (.var 7) 88) 8) 8)), (.var 4)])
          (.int IntTy.i32 (if GlTF.validIdx a.sparse.indices.bufferView nBV then 1 else 0)) :=
        hcallIdx
      have hlnotIdx := evLnotBool loc m ro _ _ (by simpa [boolVal] using hcallIdx')
      by_cases hidx : GlTF.validIdx a.sparse.indices.bufferView nBV = true
      · have htrI : truthy (boolVal (!(GlTF.validIdx a.sparse.indices.bufferView nBV))) =
            .ok false := by simp [truthy_boolVal, hidx]
        have hskipI : ExS Gen.prog ⟨loc, m, ro⟩ idxIte .normal ⟨loc, m, ro⟩ :=
          ExS.ite (a := _) (b := .skip) (bc := false) hlnotIdx htrI ExS.skip
        have hvalLoad : EvE Gen.prog ⟨loc, m, ro⟩
            (.load (.int IntTy.i32) (.field (.field (.field (.var 7) 88) 96) 0))
            (.int IntTy.i32 (GlTF.wrap32 a.sparse.values.bufferView)) :=
          evField3Load loc m ro 7 ap aq ablk h7 hm 88 96 0 IntTy.i32 4
            (GlTF.wrap32 a.sparse.values.bufferView) rfl
            (by omega) (t3_w32 a.sparse.values.bufferView)
            (by rw [show aq + 88 + 96 + 0 = aq + 184 by omega]; exact hvbv)
        have hcallVal := evCallIdxOk loc m ro _ _ a.sparse.values.bufferView nBV hnbv
          hvalLoad hlim
        have hcallVal' : EvE Gen.prog ⟨loc, m, ro⟩
            (.call 18 [(.load (.int IntTy.i32)
              (.field (.field (.field (.var 7) 88) 96) 0)), (.var 4)])
            (.int IntTy.i32 (if GlTF.validIdx a.sparse.values.bufferView nBV then 1 else 0)) :=
          hcallVal
        have hlnotVal := evLnotBool loc m ro _ _ (by simpa [boolVal] using hcallVal')
        by_cases hval : GlTF.validIdx a.sparse.values.bufferView nBV = true
        · have htrV : truthy (boolVal (!(GlTF.validIdx a.sparse.values.bufferView nBV))) =
              .ok false := by simp [truthy_boolVal, hval]
          have hskipV : ExS Gen.prog ⟨loc, m, ro⟩ valIte .normal ⟨loc, m, ro⟩ :=
            ExS.ite (a := _) (b := .skip) (bc := false) hlnotVal htrV ExS.skip
          have hInner : ExS Gen.prog ⟨loc, m, ro⟩ innerStmt .normal ⟨loc, m, ro⟩ :=
            ExS.seq hskipI hskipV
          have hSecond : ExS Gen.prog ⟨loc, m, ro⟩ secondIte .normal ⟨loc, m, ro⟩ :=
            ExS.ite (a := innerStmt) (b := .skip) (bc := true) hspLoad htrSp hInner
          have hwhole : ExS Gen.prog ⟨loc, m, ro⟩
              (.seq firstIte secondIte) .normal ⟨loc, m, ro⟩ :=
            ExS.seq hskip1 hSecond
          have hspec : accessorIdxOk a nBV = true := by
            simp [accessorIdxOk, hfirst, his0, hidx, hval]
          exact hFinal .normal hwhole (by simp [hspec])
        · have hvalF : GlTF.validIdx a.sparse.values.bufferView nBV = false :=
            Bool.eq_false_iff.mpr hval
          have htrV : truthy (boolVal (!(GlTF.validIdx a.sparse.values.bufferView nBV))) =
              .ok true := by simp [truthy_boolVal, hvalF]
          have hdestroyV : ExS Gen.prog ⟨loc, m, ro⟩ valIte
              (.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ :=
            ExS.ite (a := _) (b := .skip) (bc := true) hlnotVal htrV
              (ExS.ret (EvE.const (v := .int IntTy.i32 0)))
          have hInner : ExS Gen.prog ⟨loc, m, ro⟩ innerStmt
              (.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ :=
            ExS.seq hskipI hdestroyV
          have hSecond : ExS Gen.prog ⟨loc, m, ro⟩ secondIte
              (.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ :=
            ExS.ite (a := innerStmt) (b := .skip) (bc := true) hspLoad htrSp hInner
          have hwhole : ExS Gen.prog ⟨loc, m, ro⟩
              (.seq firstIte secondIte)
              (.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ :=
            ExS.seq hskip1 hSecond
          have hspec : accessorIdxOk a nBV = false := by
            simp [accessorIdxOk, hfirst, his0, hidx, hvalF]
          exact hFinal _ hwhole (by simp [hspec])
      · have hidxF : GlTF.validIdx a.sparse.indices.bufferView nBV = false :=
          Bool.eq_false_iff.mpr hidx
        have htrI : truthy (boolVal (!(GlTF.validIdx a.sparse.indices.bufferView nBV))) =
            .ok true := by simp [truthy_boolVal, hidxF]
        have hdestroyI : ExS Gen.prog ⟨loc, m, ro⟩ idxIte
            (.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ :=
          ExS.ite (a := _) (b := .skip) (bc := true) hlnotIdx htrI
            (ExS.ret (EvE.const (v := .int IntTy.i32 0)))
        have hSecond : ExS Gen.prog ⟨loc, m, ro⟩ secondIte
            (.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ :=
          ExS.ite (a := innerStmt) (b := .skip) (bc := true) hspLoad htrSp
            (ExS.seq_ret hdestroyI)
        have hwhole : ExS Gen.prog ⟨loc, m, ro⟩
            (.seq firstIte secondIte)
            (.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ :=
          ExS.seq hskip1 hSecond
        have hspec : accessorIdxOk a nBV = false := by
          simp [accessorIdxOk, hfirst, his0, hidxF]
        exact hFinal _ hwhole (by simp [hspec])
  · have hfirstF : GlTF.validOptIdx a.bufferView nBV = false :=
      Bool.eq_false_iff.mpr hfirst
    have htrO : truthy (boolVal (!(GlTF.validOptIdx a.bufferView nBV))) =
        .ok true := by simp [truthy_boolVal, hfirstF]
    have hdestroyO : ExS Gen.prog ⟨loc, m, ro⟩ firstIte
        (.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ :=
      ExS.ite (a := _) (b := .skip) (bc := true) hlnotOpt htrO
        (ExS.ret (EvE.const (v := .int IntTy.i32 0)))
    have hwhole : ExS Gen.prog ⟨loc, m, ro⟩
        (.seq firstIte secondIte) (.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ :=
      ExS.seq_ret hdestroyO
    have hspec : accessorIdxOk a nBV = false := by
      simp [accessorIdxOk, hfirstF]
    exact hFinal _ hwhole (by simp [hspec])

theorem indices_loop1_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block) (accbase : Loc) (ablk : Block) (mo : Model)
    (h0 : loc 0 = some (.ptr mp mq))
    (h1 : loc 1 = some (.int IntTy.u32 0))
    (h4 : loc 4 = some (.int IntTy.u32 mo.bufferViews.length))
    (hm : m mp = some mblk) (hmblk : mq + 68 ≤ mblk.length)
    (hacptr : 0 < mo.accessors.length → List.take 8 (List.drop (mq + 8) mblk) =
      encodeLE 8 (ptrPack (.ptr accbase.b accbase.o)))
    (hacbase : accbase.Ok)
    (haccount : List.take 4 (List.drop (mq + 16) mblk) =
      encodeLE 4 mo.accessors.length)
    (halen32 : mo.accessors.length < 4294967296)
    (hnbv32 : mo.bufferViews.length < 4294967296)
    (haccs : AccArrayAt m accbase ablk mo.accessors) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop1
      (if mo.accessors.all (fun a => accessorIdxOk a mo.bufferViews.length) then .normal
       else .ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 0 = loc 0 := by
  let cond : Expr := .bin .lt (some IntTy.u32) (.var 1)
    (.load (.int IntTy.u32) (.field (.var 0) 16))
  let okAt : Nat → Bool := fun i =>
    match mo.accessors[i]? with
    | some a => accessorIdxOk a mo.bufferViews.length
    | none => true
  let Inv : Nat → State → Prop := fun i st =>
    st.mem = m ∧ st.locals 0 = some (.ptr mp mq) ∧
      st.locals 1 = some (.int IntTy.u32 i) ∧
      st.locals 4 = some (.int IntTy.u32 mo.bufferViews.length)
  let Keep : State → Prop := fun st =>
    st.mem = m ∧ st.locals 0 = some (.ptr mp mq)
  have hcond : ∀ i st, i ≤ mo.accessors.length → Inv i st →
      EvE Gen.prog st cond (boolVal (decide (i < mo.accessors.length))) := by
    intro i st hle hInv
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1, hlc4⟩
    dsimp at hmm hlc0 hlc1 hlc4
    subst mm
    have hcnt : EvE Gen.prog ⟨lc, m, rr⟩
        (.load (.int IntTy.u32) (.field (.var 0) 16))
        (.int IntTy.u32 mo.accessors.length) :=
      evFieldU32 lc m rr 0 mp mq mblk hlc0 hm 16 mo.accessors.length
        (by omega) halen32 haccount
    exact EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 1) hlc1) hcnt
      (evalBin_lt_u32 i mo.accessors.length (by omega) halen32)
  have hbodyOut : ∀ i lc rr (hilt : i < mo.accessors.length),
      lc 1 = some (.int IntTy.u32 i) →
      lc 4 = some (.int IntTy.u32 mo.bufferViews.length) →
      lc 0 = some (.ptr mp mq) →
      ExS Gen.prog ⟨lc, m, rr⟩
        (.seq (.set 7 (.index (.load .ptr (.field (.var 0) 8)) (.var 1) 416))
          indices_loop1Rest)
        (if accessorIdxOk (mo.accessors[i]'hilt) mo.bufferViews.length then .normal
         else .ret (some (.int IntTy.i32 0)))
        ⟨lc.upd 7 (.ptr accbase.b (accbase.o + i * 416)), m, rr⟩ := by
    intro i lc rr hilt hlc1 hlc4 hlc0
    let a : Accessor := mo.accessors[i]'hilt
    have hbase : EvE Gen.prog ⟨lc, m, rr⟩
        (.load .ptr (.field (.var 0) 8)) (.ptr accbase.b accbase.o) :=
      evLoadPtrQ lc m rr 0 mp mq mblk hlc0 hm 8 accbase
        (by omega) hacbase (hacptr (by omega))
    have hidx : EvE Gen.prog ⟨lc, m, rr⟩
        (.index (.load .ptr (.field (.var 0) 8)) (.var 1) 416)
        (.ptr accbase.b (accbase.o + i * 416)) := by
      simpa using evIndexPtrVar lc m rr 1 accbase.b accbase.o i ablk
        (.load .ptr (.field (.var 0) 8)) 416 hbase hlc1
        (by have := haccs.hbnd i hilt; omega) haccs.hm
    have hset7 : ExS Gen.prog ⟨lc, m, rr⟩
        (.set 7 (.index (.load .ptr (.field (.var 0) 8)) (.var 1) 416))
        .normal ⟨lc.upd 7 (.ptr accbase.b (accbase.o + i * 416)), m, rr⟩ :=
      ExS.set (i := 7) (v := .ptr accbase.b (accbase.o + i * 416)) hidx
    let lcA := lc.upd 7 (.ptr accbase.b (accbase.o + i * 416))
    have h7A : lcA 7 = some (.ptr accbase.b (accbase.o + i * 416)) := by
      simp [lcA, Locals.upd]
    have h4A : lcA 4 = some (.int IntTy.u32 mo.bufferViews.length) := by
      show (lc.upd 7 (.ptr accbase.b (accbase.o + i * 416))) 4 = _
      rw [show (lc.upd 7 (.ptr accbase.b (accbase.o + i * 416))) 4 = lc 4 from by simp [Locals.upd]]
      exact hlc4
    rcases haccs.hamap i hilt with
      ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11⟩
    have hrest := indices_loop1Rest_exs lcA m rr accbase.b (accbase.o + i * 416) ablk a
      mo.bufferViews.length h7A h4A hnbv32 haccs.hm
      (by have := haccs.hbnd i hilt; omega)
      (by simpa [a] using hm0) (by simpa [a] using hm5)
      (by simpa [a] using hm8) (by simpa [a] using hm10)
    have hseq := ExS.seq hset7 hrest
    simpa [lcA, indices_loop1Rest] using hseq
  have hok : ∀ i st, i < mo.accessors.length → Inv i st → okAt i = true →
      ∃ stB stS, ExS Gen.prog st
          (.seq (.set 7 (.index (.load .ptr (.field (.var 0) 8)) (.var 1) 416))
            indices_loop1Rest) .normal stB ∧
        ExS Gen.prog stB (incStmt 1) .normal stS ∧ Inv (i + 1) stS := by
    intro i st hilt hInv hOk
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1, hlc4⟩
    dsimp at hmm hlc0 hlc1 hlc4
    subst mm
    let a : Accessor := mo.accessors[i]'hilt
    have hokV : accessorIdxOk a mo.bufferViews.length = true := by
      simpa [okAt, List.getElem?_eq_getElem hilt, a] using hOk
    have hbody := hbodyOut i lc rr hilt hlc1 hlc4 hlc0
    have hbodyN : ExS Gen.prog ⟨lc, m, rr⟩
        (.seq (.set 7 (.index (.load .ptr (.field (.var 0) 8)) (.var 1) 416))
          indices_loop1Rest) .normal
        ⟨lc.upd 7 (.ptr accbase.b (accbase.o + i * 416)), m, rr⟩ := by
      simpa [a, hokV] using hbody
    let lcA := lc.upd 7 (.ptr accbase.b (accbase.o + i * 416))
    have hlcA1 : lcA 1 = some (.int IntTy.u32 i) := by
      rw [show lcA 1 = lc 1 from by simp [lcA, Locals.upd]]
      exact hlc1
    have hstep := incStep_exs 1 lcA m rr i (by omega) (by omega) hlcA1
    refine ⟨⟨lcA, m, rr⟩, ⟨lcA.upd 1 (.int IntTy.u32 (i + 1)), m, rr⟩, hbodyN, hstep, ?_⟩
    refine ⟨rfl, ?_, ?_, ?_⟩
    · show (lcA.upd 1 (.int IntTy.u32 (i + 1))) 0 = some (.ptr mp mq)
      rw [show (lcA.upd 1 (.int IntTy.u32 (i + 1))) 0 = lcA 0 from by simp [Locals.upd]]
      show lcA 0 = some (.ptr mp mq)
      rw [show lcA 0 = lc 0 from by simp [lcA, Locals.upd]]
      exact hlc0
    · simp [Locals.upd]
    · show (lcA.upd 1 (.int IntTy.u32 (i + 1))) 4 =
          some (.int IntTy.u32 mo.bufferViews.length)
      rw [show (lcA.upd 1 (.int IntTy.u32 (i + 1))) 4 = lcA 4 from by simp [Locals.upd]]
      show lcA 4 = some (.int IntTy.u32 mo.bufferViews.length)
      rw [show lcA 4 = lc 4 from by simp [lcA, Locals.upd]]
      exact hlc4
  have hfail : ∀ i st, i < mo.accessors.length → Inv i st → okAt i = false →
      ∃ stF, ExS Gen.prog st
        (.seq (.set 7 (.index (.load .ptr (.field (.var 0) 8)) (.var 1) 416))
          indices_loop1Rest)
        (.ret (some (.int IntTy.i32 0))) stF ∧ Keep stF := by
    intro i st hilt hInv hOkF
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1, hlc4⟩
    dsimp at hmm hlc0 hlc1 hlc4
    subst mm
    let a : Accessor := mo.accessors[i]'hilt
    have hokF : accessorIdxOk a mo.bufferViews.length = false := by
      simpa [okAt, List.getElem?_eq_getElem hilt, a] using hOkF
    have hbody := hbodyOut i lc rr hilt hlc1 hlc4 hlc0
    have hbodyR : ExS Gen.prog ⟨lc, m, rr⟩
        (.seq (.set 7 (.index (.load .ptr (.field (.var 0) 8)) (.var 1) 416))
          indices_loop1Rest)
        (.ret (some (.int IntTy.i32 0)))
        ⟨lc.upd 7 (.ptr accbase.b (accbase.o + i * 416)), m, rr⟩ := by
      simpa [a, hokF] using hbody
    let lcA := lc.upd 7 (.ptr accbase.b (accbase.o + i * 416))
    refine ⟨⟨lcA, m, rr⟩, hbodyR, rfl, ?_⟩
    show lcA 0 = some (.ptr mp mq)
    rw [show lcA 0 = lc 0 from by simp [lcA, Locals.upd]]
    exact hlc0
  have hkeep : ∀ i st, Inv i st → Keep st := by
    intro i st hInv; exact ⟨hInv.1, hInv.2.1⟩
  have hloop := loop_exs_gen Gen.prog mo.accessors.length cond
    (.seq (.set 7 (.index (.load .ptr (.field (.var 0) 8)) (.var 1) 416))
      indices_loop1Rest)
    (incStmt 1) okAt Inv Keep hcond hok hfail hkeep
    0 ⟨loc, m, ro⟩ (by omega) ⟨rfl, h0, h1, h4⟩
  obtain ⟨st', hL, hKeep⟩ := hloop
  have hrange : okRange okAt mo.accessors.length 0 =
      mo.accessors.all (fun a => accessorIdxOk a mo.bufferViews.length) := by
    apply okRange_all
    intro i hi
    simp [okAt, List.getElem?_eq_getElem hi]
  have hloopEq : Gen.tg3__indices_ok_loop1 =
      .loop (.ite cond
        (.seq (.set 7 (.index (.load .ptr (.field (.var 0) 8)) (.var 1) 416))
          indices_loop1Rest)
        .brk) (incStmt 1) := by
    dsimp [cond, indices_loop1Rest, incStmt]; rfl
  refine ⟨st', ?_, hKeep.1, ?_⟩
  · rw [hloopEq]
    simpa [hrange] using hL
  · exact hKeep.2.trans h0.symm


structure I32FieldArrayAt (m : Mem) (base : Loc) (blk : Block)
    (stride foff : Nat) (vals : List Int32) : Prop where
  hm : m base.b = some blk
  hbnd : ∀ i (hi : i < vals.length), base.o + i * stride + foff + 4 ≤ blk.length
  hval : ∀ i (hi : i < vals.length),
    List.take 4 (List.drop (base.o + i * stride + foff) blk) =
      encodeLE 4 (GlTF.wrap32 (vals[i]'hi))

theorem idx_array_loop_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block)
    (countOff ptrOff : Nat)
    (abase : Loc) (ablk : Block)
    (stride foff : Nat) (vals : List Int32)
    (valExpr limExpr : Expr) (fid : Nat) (chk : Int32 → Bool)
    (lim lv4 : Nat)
    (h0 : loc 0 = some (.ptr mp mq))
    (h1 : loc 1 = some (.int IntTy.u32 0))
    (h4 : loc 4 = some (.int IntTy.u32 lv4))
    (hm : m mp = some mblk)
    (hptr : 0 < vals.length → List.take 8 (List.drop (mq + ptrOff) mblk) =
      encodeLE 8 (ptrPack (.ptr abase.b abase.o)))
    (hptrB : mq + ptrOff + 8 ≤ mblk.length)
    (habase : abase.Ok)
    (hcount : List.take 4 (List.drop (mq + countOff) mblk) =
      encodeLE 4 vals.length)
    (hcountB : mq + countOff + 4 ≤ mblk.length)
    (hcnt32 : vals.length < 4294967296)
    (harr : I32FieldArrayAt m abase ablk stride foff vals)
    (hlim32 : lim < 4294967296)
    (hvalAt : ∀ (lc : Locals) (rr : Bool) i (hi : i < vals.length),
      lc 0 = some (.ptr mp mq) → lc 1 = some (.int IntTy.u32 i) →
      EvE Gen.prog ⟨lc, m, rr⟩ valExpr (.int IntTy.i32 (GlTF.wrap32 (vals[i]'hi))))
    (hlimEv : ∀ (lc : Locals) (rr : Bool),
      lc 0 = some (.ptr mp mq) → lc 4 = some (.int IntTy.u32 lv4) →
      EvE Gen.prog ⟨lc, m, rr⟩ limExpr (.int IntTy.u32 lim))
    (hcall : ∀ (lc : Locals) (rr : Bool) (vE lE : Expr) (ix : Int32),
      EvE Gen.prog ⟨lc, m, rr⟩ vE (.int IntTy.i32 (GlTF.wrap32 ix)) →
      EvE Gen.prog ⟨lc, m, rr⟩ lE (.int IntTy.u32 lim) →
      EvE Gen.prog ⟨lc, m, rr⟩ (.call fid [vE, lE])
        (.int IntTy.i32 (if chk ix then 1 else 0))) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩
      (Stmt.loop
        (.ite (.bin .lt (some IntTy.u32) (.var 1)
          (.load (.int IntTy.u32) (.field (.var 0) countOff)))
          (.ite (.un .lnot IntTy.i32 (.call fid [valExpr, limExpr]))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          .brk)
        (incStmt 1))
      (if vals.all chk then Outcome.normal
       else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 0 = loc 0 := by
  let cond : Expr := .bin .lt (some IntTy.u32) (.var 1)
    (.load (.int IntTy.u32) (.field (.var 0) countOff))
  let body : Stmt :=
    .ite (.un .lnot IntTy.i32 (.call fid [valExpr, limExpr]))
      (.ret (some (.const (.int IntTy.i32 0)))) .skip
  let okAt : Nat → Bool := fun i =>
    match vals[i]? with
    | some v => chk v
    | none => true
  let Inv : Nat → State → Prop := fun i st =>
    st.mem = m ∧ st.locals 0 = some (.ptr mp mq) ∧
      st.locals 1 = some (.int IntTy.u32 i) ∧
      st.locals 4 = some (.int IntTy.u32 lv4)
  let Keep : State → Prop := fun st =>
    st.mem = m ∧ st.locals 0 = some (.ptr mp mq)
  have hcond : ∀ i st, i ≤ vals.length → Inv i st →
      EvE Gen.prog st cond (boolVal (decide (i < vals.length))) := by
    intro i st hile hInv
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1, hlc4⟩
    dsimp at hmm hlc0 hlc1 hlc4
    subst mm
    have hcnt : EvE Gen.prog ⟨lc, m, rr⟩
        (.load (.int IntTy.u32) (.field (.var 0) countOff))
        (.int IntTy.u32 vals.length) :=
      evFieldU32 lc m rr 0 mp mq mblk hlc0 hm countOff vals.length
        hcountB hcnt32 hcount
    exact EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 1) hlc1) hcnt
      (evalBin_lt_u32 i vals.length (by omega) hcnt32)
  have hok : ∀ i st, i < vals.length → Inv i st → okAt i = true →
      ∃ stB stS, ExS Gen.prog st body Outcome.normal stB ∧
        ExS Gen.prog stB (incStmt 1) Outcome.normal stS ∧ Inv (i + 1) stS := by
    intro i st hilt hInv hOk
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1, hlc4⟩
    dsimp at hmm hlc0 hlc1 hlc4
    subst mm
    have hokV : chk (vals[i]'hilt) = true := by
      simpa [okAt, List.getElem?_eq_getElem hilt] using hOk
    have hvalE := hvalAt lc rr i hilt hlc0 hlc1
    have hlimE := hlimEv lc rr hlc0 hlc4
    have hcallE := hcall lc rr valExpr limExpr (vals[i]'hilt) hvalE hlimE
    have hlnot := evLnotBool lc m rr _ _ (by simpa [boolVal] using hcallE)
    have htr : truthy (boolVal (!(chk (vals[i]'hilt)))) = .ok false := by
      simp [truthy_boolVal, hokV]
    have hite : ExS Gen.prog ⟨lc, m, rr⟩ body Outcome.normal ⟨lc, m, rr⟩ :=
      ExS.ite (a := _) (b := .skip) (bc := false) hlnot htr ExS.skip
    have hstep := incStep_exs 1 lc m rr i (by omega) (by omega) hlc1
    refine ⟨⟨lc, m, rr⟩, ⟨lc.upd 1 (.int IntTy.u32 (i + 1)), m, rr⟩, hite, hstep, ?_⟩
    refine ⟨rfl, ?_, ?_, ?_⟩
    · show (lc.upd 1 (.int IntTy.u32 (i + 1))) 0 = some (.ptr mp mq)
      rw [show (lc.upd 1 (.int IntTy.u32 (i + 1))) 0 = lc 0 from by simp [Locals.upd]]
      exact hlc0
    · simp [Locals.upd]
    · show (lc.upd 1 (.int IntTy.u32 (i + 1))) 4 = some (.int IntTy.u32 lv4)
      rw [show (lc.upd 1 (.int IntTy.u32 (i + 1))) 4 = lc 4 from by simp [Locals.upd]]
      exact hlc4
  have hfail : ∀ i st, i < vals.length → Inv i st → okAt i = false →
      ∃ stF, ExS Gen.prog st body
        (Outcome.ret (some (.int IntTy.i32 0))) stF ∧ Keep stF := by
    intro i st hilt hInv hOkF
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1, hlc4⟩
    dsimp at hmm hlc0 hlc1 hlc4
    subst mm
    have hokF : chk (vals[i]'hilt) = false := by
      simpa [okAt, List.getElem?_eq_getElem hilt] using hOkF
    have hvalE := hvalAt lc rr i hilt hlc0 hlc1
    have hlimE := hlimEv lc rr hlc0 hlc4
    have hcallE := hcall lc rr valExpr limExpr (vals[i]'hilt) hvalE hlimE
    have hlnot := evLnotBool lc m rr _ _ (by simpa [boolVal] using hcallE)
    have htr : truthy (boolVal (!(chk (vals[i]'hilt)))) = .ok true := by
      simp [truthy_boolVal, hokF]
    have hite : ExS Gen.prog ⟨lc, m, rr⟩ body
        (Outcome.ret (some (.int IntTy.i32 0))) ⟨lc, m, rr⟩ :=
      ExS.ite (a := _) (b := .skip) (bc := true) hlnot htr
        (ExS.ret (EvE.const (v := .int IntTy.i32 0)))
    exact ⟨⟨lc, m, rr⟩, hite, rfl, hlc0⟩
  have hkeep : ∀ i st, Inv i st → Keep st := by
    intro i st hInv; exact ⟨hInv.1, hInv.2.1⟩
  have hloop := loop_exs_gen Gen.prog vals.length cond body (incStmt 1)
    okAt Inv Keep hcond hok hfail hkeep 0 ⟨loc, m, ro⟩ (by omega)
    ⟨rfl, h0, h1, h4⟩
  obtain ⟨st', hL, hKeep⟩ := hloop
  have hrange : okRange okAt vals.length 0 = vals.all chk := by
    apply okRange_all
    intro i hi
    simp [okAt, List.getElem?_eq_getElem hi]
  refine ⟨st', ?_, hKeep.1, ?_⟩
  · have hloopEq : (Stmt.loop
        (.ite (.bin .lt (some IntTy.u32) (.var 1)
          (.load (.int IntTy.u32) (.field (.var 0) countOff)))
          (.ite (.un .lnot IntTy.i32 (.call fid [valExpr, limExpr]))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          .brk)
        (incStmt 1)) = (Stmt.loop (.ite cond body .brk) (incStmt 1)) := by
      dsimp [cond, body]
    rw [hloopEq]
    simpa [hrange] using hL
  · exact hKeep.2.trans h0.symm


theorem evLoadI32IndexDirect (loc : Locals) (m : Mem) (ro : Bool)
    (base : Expr) (bf bq stride off j v : Nat) (blk : Block)
    (hb : EvE Gen.prog ⟨loc, m, ro⟩ base (.ptr bf bq))
    (hj : loc j = some (.int IntTy.u32 off))
    (hm : m bf = some blk)
    (hbnd : bq + off * stride + 4 ≤ blk.length)
    (hv : v < 4294967296)
    (he : List.take 4 (List.drop (bq + off * stride) blk) = encodeLE 4 v) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.load (.int IntTy.i32) (.index base (.var j) stride))
      (.int IntTy.i32 v) := by
  have hidx : EvE Gen.prog ⟨loc, m, ro⟩ (.index base (.var j) stride)
      (.ptr bf (bq + off * stride)) := by
    simpa using evIndexPtrVar loc m ro j bf bq off blk base stride hb hj
      (by omega) hm
  exact evLoadIntAt loc m ro _ bf (bq + off * stride) blk IntTy.i32 4 v
    hidx rfl hm hbnd hv he

theorem indices_loop11_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block) (imgbase : Loc) (imgblk : Block) (mo : Model)
    (h0 : loc 0 = some (.ptr mp mq))
    (h1 : loc 1 = some (.int IntTy.u32 0))
    (h4 : loc 4 = some (.int IntTy.u32 mo.bufferViews.length))
    (hm : m mp = some mblk) (hmblk : mq + 148 ≤ mblk.length)
    (hiptr : 0 < mo.images.length → List.take 8 (List.drop (mq + 136) mblk) =
      encodeLE 8 (ptrPack (.ptr imgbase.b imgbase.o)))
    (himgbase : imgbase.Ok)
    (himgcount : List.take 4 (List.drop (mq + 144) mblk) =
      encodeLE 4 mo.images.length)
    (himg32 : mo.images.length < 4294967296)
    (hnbv32 : mo.bufferViews.length < 4294967296)
    (harr : I32FieldArrayAt m imgbase imgblk 176 56
      (mo.images.map (fun im => im.bufferView))) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop11
      (if mo.images.all (fun im => GlTF.validOptIdx im.bufferView mo.bufferViews.length)
       then Outcome.normal
       else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 0 = loc 0 := by
  let valExpr : Expr :=
    .load (.int IntTy.i32)
      (.field (.index (.load .ptr (.field (.var 0) 136)) (.var 1) 176) 56)
  let limExpr : Expr := .var 4
  let chk : Int32 → Bool := fun v => GlTF.validOptIdx v mo.bufferViews.length
  let vals : List Int32 := mo.images.map (fun im => im.bufferView)
  have hcountVals : List.take 4 (List.drop (mq + 144) mblk) =
      encodeLE 4 vals.length := by
    simpa [vals] using himgcount
  have hvalAt : ∀ (lc : Locals) (rr : Bool) i (hi : i < vals.length),
      lc 0 = some (.ptr mp mq) → lc 1 = some (.int IntTy.u32 i) →
      EvE Gen.prog ⟨lc, m, rr⟩ valExpr
        (.int IntTy.i32 (GlTF.wrap32 (vals[i]'hi))) := by
    intro lc rr i hi hlc0 hlc1
    have hbase : EvE Gen.prog ⟨lc, m, rr⟩
        (.load .ptr (.field (.var 0) 136)) (.ptr imgbase.b imgbase.o) :=
      evLoadPtrQ lc m rr 0 mp mq mblk hlc0 hm 136 imgbase
        (by omega) himgbase (hiptr (by simpa [vals] using Nat.zero_lt_of_lt hi))
    have hbnd : imgbase.o + i * 176 + 56 + 4 ≤ imgblk.length := harr.hbnd i hi
    have hfield : List.take 4 (List.drop (imgbase.o + i * 176 + 56) imgblk) =
        encodeLE 4 (GlTF.wrap32 (vals[i]'hi)) := harr.hval i hi
    exact evLoadI32IndexField lc m rr
      (.load .ptr (.field (.var 0) 136)) imgbase.b imgbase.o 176 56 i 1
      (GlTF.wrap32 (vals[i]'hi)) imgblk hbase hlc1 harr.hm
      (by omega) (t3_w32 (vals[i]'hi)) (by simpa using hfield)
  have hlimEv : ∀ (lc : Locals) (rr : Bool),
      lc 0 = some (.ptr mp mq) →
      lc 4 = some (.int IntTy.u32 mo.bufferViews.length) →
      EvE Gen.prog ⟨lc, m, rr⟩ limExpr (.int IntTy.u32 mo.bufferViews.length) := by
    intro lc rr hlc0 hlc4
    exact EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 4) hlc4
  have hcall : ∀ (lc : Locals) (rr : Bool) (vE lE : Expr) (ix : Int32),
      EvE Gen.prog ⟨lc, m, rr⟩ vE (.int IntTy.i32 (GlTF.wrap32 ix)) →
      EvE Gen.prog ⟨lc, m, rr⟩ lE (.int IntTy.u32 mo.bufferViews.length) →
      EvE Gen.prog ⟨lc, m, rr⟩ (.call 19 [vE, lE])
        (.int IntTy.i32 (if chk ix then 1 else 0)) := by
    intro lc rr vE lE ix hv hl
    exact evCallOptIdxOk lc m rr vE lE ix mo.bufferViews.length hnbv32 hv hl
  have hloop := idx_array_loop_exs (loc := loc) (m := m) (ro := ro)
    (mp := mp) (mq := mq) (mblk := mblk) (countOff := 144) (ptrOff := 136)
    (abase := imgbase) (ablk := imgblk) (stride := 176) (foff := 56)
    (vals := vals) (valExpr := valExpr) (limExpr := limExpr) (fid := 19)
    (chk := chk) (lim := mo.bufferViews.length) (lv4 := mo.bufferViews.length)
    h0 h1 h4 hm (fun h' => hiptr (by simpa [vals] using h')) (by omega) himgbase hcountVals (by omega)
    (by simpa [vals] using himg32) harr hnbv32 hvalAt hlimEv hcall
  obtain ⟨st', hL, hKeepM, hKeep0⟩ := hloop
  have hall : vals.all chk =
      mo.images.all (fun im => GlTF.validOptIdx im.bufferView mo.bufferViews.length) := by
    simp [vals, chk, List.all_map, Function.comp_def]
  have hloopEq : Gen.tg3__indices_ok_loop11 =
      .loop
        (.ite (.bin .lt (some IntTy.u32) (.var 1)
          (.load (.int IntTy.u32) (.field (.var 0) 144)))
          (.ite (.un .lnot IntTy.i32 (.call 19 [valExpr, limExpr]))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          .brk)
        (incStmt 1) := by
    dsimp [valExpr, limExpr, incStmt]; rfl
  refine ⟨st', ?_, hKeepM, ?_⟩
  · rw [hloopEq]
    simpa [hall] using hL
  · exact hKeep0



theorem indices_loop22_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block) (asbase : Loc) (asblk : Block) (mo : Model)
    (h0 : loc 0 = some (.ptr mp mq))
    (h1 : loc 1 = some (.int IntTy.u32 0))
    (h4 : loc 4 = some (.int IntTy.u32 mo.bufferViews.length))
    (hm : m mp = some mblk) (hmblk : mq + 260 ≤ mblk.length)
    (hasptr : 0 < mo.audioSources.length → List.take 8 (List.drop (mq + 248) mblk) =
      encodeLE 8 (ptrPack (.ptr asbase.b asbase.o)))
    (hasbase : asbase.Ok)
    (hascount : List.take 4 (List.drop (mq + 256) mblk) =
      encodeLE 4 mo.audioSources.length)
    (has32 : mo.audioSources.length < 4294967296)
    (hnbv32 : mo.bufferViews.length < 4294967296)
    (harr : I32FieldArrayAt m asbase asblk 128 32
      (mo.audioSources.map (fun a => a.bufferView))) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop22
      (if mo.audioSources.all (fun a => GlTF.validOptIdx a.bufferView mo.bufferViews.length)
       then Outcome.normal
       else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 0 = loc 0 := by
  let valExpr : Expr :=
    .load (.int IntTy.i32)
      (.field (.index (.load .ptr (.field (.var 0) 248)) (.var 1) 128) 32)
  let limExpr : Expr := .var 4
  let chk : Int32 → Bool := fun v => GlTF.validOptIdx v mo.bufferViews.length
  let vals : List Int32 := mo.audioSources.map (fun a => a.bufferView)
  have hcountVals : List.take 4 (List.drop (mq + 256) mblk) =
      encodeLE 4 vals.length := by
    simpa [vals] using hascount
  have hvalAt : ∀ (lc : Locals) (rr : Bool) i (hi : i < vals.length),
      lc 0 = some (.ptr mp mq) → lc 1 = some (.int IntTy.u32 i) →
      EvE Gen.prog ⟨lc, m, rr⟩ valExpr
        (.int IntTy.i32 (GlTF.wrap32 (vals[i]'hi))) := by
    intro lc rr i hi hlc0 hlc1
    have hbase : EvE Gen.prog ⟨lc, m, rr⟩
        (.load .ptr (.field (.var 0) 248)) (.ptr asbase.b asbase.o) :=
      evLoadPtrQ lc m rr 0 mp mq mblk hlc0 hm 248 asbase
        (by omega) hasbase (hasptr (by simpa [vals] using Nat.zero_lt_of_lt hi))
    have hbnd : asbase.o + i * 128 + 32 + 4 ≤ asblk.length := harr.hbnd i hi
    have hfield : List.take 4 (List.drop (asbase.o + i * 128 + 32) asblk) =
        encodeLE 4 (GlTF.wrap32 (vals[i]'hi)) := harr.hval i hi
    exact evLoadI32IndexField lc m rr
      (.load .ptr (.field (.var 0) 248)) asbase.b asbase.o 128 32 i 1
      (GlTF.wrap32 (vals[i]'hi)) asblk hbase hlc1 harr.hm
      (by omega) (t3_w32 (vals[i]'hi)) (by simpa using hfield)
  have hlimEv : ∀ (lc : Locals) (rr : Bool),
      lc 0 = some (.ptr mp mq) →
      lc 4 = some (.int IntTy.u32 mo.bufferViews.length) →
      EvE Gen.prog ⟨lc, m, rr⟩ limExpr (.int IntTy.u32 mo.bufferViews.length) := by
    intro lc rr hlc0 hlc4
    exact EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 4) hlc4
  have hcall : ∀ (lc : Locals) (rr : Bool) (vE lE : Expr) (ix : Int32),
      EvE Gen.prog ⟨lc, m, rr⟩ vE (.int IntTy.i32 (GlTF.wrap32 ix)) →
      EvE Gen.prog ⟨lc, m, rr⟩ lE (.int IntTy.u32 mo.bufferViews.length) →
      EvE Gen.prog ⟨lc, m, rr⟩ (.call 19 [vE, lE])
        (.int IntTy.i32 (if chk ix then 1 else 0)) := by
    intro lc rr vE lE ix hv hl
    exact evCallOptIdxOk lc m rr vE lE ix mo.bufferViews.length hnbv32 hv hl
  have hloop := idx_array_loop_exs (loc := loc) (m := m) (ro := ro)
    (mp := mp) (mq := mq) (mblk := mblk) (countOff := 256) (ptrOff := 248)
    (abase := asbase) (ablk := asblk) (stride := 128) (foff := 32)
    (vals := vals) (valExpr := valExpr) (limExpr := limExpr) (fid := 19)
    (chk := chk) (lim := mo.bufferViews.length) (lv4 := mo.bufferViews.length)
    h0 h1 h4 hm (fun h' => hasptr (by simpa [vals] using h')) (by omega) hasbase hcountVals (by omega)
    (by simpa [vals] using has32) harr hnbv32 hvalAt hlimEv hcall
  obtain ⟨st', hL, hKeepM, hKeep0⟩ := hloop
  have hall : vals.all chk =
      mo.audioSources.all (fun a => GlTF.validOptIdx a.bufferView mo.bufferViews.length) := by
    simp [vals, chk, List.all_map, Function.comp_def]
  have hloopEq : Gen.tg3__indices_ok_loop22 =
      .loop
        (.ite (.bin .lt (some IntTy.u32) (.var 1)
          (.load (.int IntTy.u32) (.field (.var 0) 256)))
          (.ite (.un .lnot IntTy.i32 (.call 19 [valExpr, limExpr]))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          .brk)
        (incStmt 1) := by
    dsimp [valExpr, limExpr, incStmt]; rfl
  refine ⟨st', ?_, hKeepM, hKeep0⟩
  rw [hloopEq]
  simpa [hall] using hL

theorem indices_loop23_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block) (aebase : Loc) (aeblk : Block) (mo : Model)
    (h0 : loc 0 = some (.ptr mp mq))
    (h1 : loc 1 = some (.int IntTy.u32 0))
    (h4 : loc 4 = some (.int IntTy.u32 mo.bufferViews.length))
    (hm : m mp = some mblk) (hmblk : mq + 260 ≤ mblk.length)
    (haeptr : 0 < mo.audioEmitters.length → List.take 8 (List.drop (mq + 232) mblk) =
      encodeLE 8 (ptrPack (.ptr aebase.b aebase.o)))
    (haebase : aebase.Ok)
    (haecount : List.take 4 (List.drop (mq + 240) mblk) =
      encodeLE 4 mo.audioEmitters.length)
    (hae32 : mo.audioEmitters.length < 4294967296)
    (hascount : List.take 4 (List.drop (mq + 256) mblk) =
      encodeLE 4 mo.audioSources.length)
    (has32 : mo.audioSources.length < 4294967296)
    (harr : I32FieldArrayAt m aebase aeblk 264 184
      (mo.audioEmitters.map (fun e => e.source))) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop23
      (if mo.audioEmitters.all (fun e => GlTF.validOptIdx e.source mo.audioSources.length)
       then Outcome.normal
       else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 0 = loc 0 := by
  let valExpr : Expr :=
    .load (.int IntTy.i32)
      (.field (.index (.load .ptr (.field (.var 0) 232)) (.var 1) 264) 184)
  let limExpr : Expr := .load (.int IntTy.u32) (.field (.var 0) 256)
  let chk : Int32 → Bool := fun v => GlTF.validOptIdx v mo.audioSources.length
  let vals : List Int32 := mo.audioEmitters.map (fun e => e.source)
  have hcountVals : List.take 4 (List.drop (mq + 240) mblk) =
      encodeLE 4 vals.length := by
    simpa [vals] using haecount
  have hvalAt : ∀ (lc : Locals) (rr : Bool) i (hi : i < vals.length),
      lc 0 = some (.ptr mp mq) → lc 1 = some (.int IntTy.u32 i) →
      EvE Gen.prog ⟨lc, m, rr⟩ valExpr
        (.int IntTy.i32 (GlTF.wrap32 (vals[i]'hi))) := by
    intro lc rr i hi hlc0 hlc1
    have hbase : EvE Gen.prog ⟨lc, m, rr⟩
        (.load .ptr (.field (.var 0) 232)) (.ptr aebase.b aebase.o) :=
      evLoadPtrQ lc m rr 0 mp mq mblk hlc0 hm 232 aebase
        (by omega) haebase (haeptr (by simpa [vals] using Nat.zero_lt_of_lt hi))
    have hbnd : aebase.o + i * 264 + 184 + 4 ≤ aeblk.length := harr.hbnd i hi
    have hfield : List.take 4 (List.drop (aebase.o + i * 264 + 184) aeblk) =
        encodeLE 4 (GlTF.wrap32 (vals[i]'hi)) := harr.hval i hi
    exact evLoadI32IndexField lc m rr
      (.load .ptr (.field (.var 0) 232)) aebase.b aebase.o 264 184 i 1
      (GlTF.wrap32 (vals[i]'hi)) aeblk hbase hlc1 harr.hm
      (by omega) (t3_w32 (vals[i]'hi)) (by simpa using hfield)
  have hlimEv : ∀ (lc : Locals) (rr : Bool),
      lc 0 = some (.ptr mp mq) →
      lc 4 = some (.int IntTy.u32 mo.bufferViews.length) →
      EvE Gen.prog ⟨lc, m, rr⟩ limExpr (.int IntTy.u32 mo.audioSources.length) := by
    intro lc rr hlc0 hlc4
    exact evFieldU32 lc m rr 0 mp mq mblk hlc0 hm 256 mo.audioSources.length
      (by omega) has32 hascount
  have hcall : ∀ (lc : Locals) (rr : Bool) (vE lE : Expr) (ix : Int32),
      EvE Gen.prog ⟨lc, m, rr⟩ vE (.int IntTy.i32 (GlTF.wrap32 ix)) →
      EvE Gen.prog ⟨lc, m, rr⟩ lE (.int IntTy.u32 mo.audioSources.length) →
      EvE Gen.prog ⟨lc, m, rr⟩ (.call 19 [vE, lE])
        (.int IntTy.i32 (if chk ix then 1 else 0)) := by
    intro lc rr vE lE ix hv hl
    exact evCallOptIdxOk lc m rr vE lE ix mo.audioSources.length has32 hv hl
  have hloop := idx_array_loop_exs (loc := loc) (m := m) (ro := ro)
    (mp := mp) (mq := mq) (mblk := mblk) (countOff := 240) (ptrOff := 232)
    (abase := aebase) (ablk := aeblk) (stride := 264) (foff := 184)
    (vals := vals) (valExpr := valExpr) (limExpr := limExpr) (fid := 19)
    (chk := chk) (lim := mo.audioSources.length) (lv4 := mo.bufferViews.length)
    h0 h1 h4 hm (fun h' => haeptr (by simpa [vals] using h')) (by omega) haebase hcountVals (by omega)
    (by simpa [vals] using hae32) harr has32 hvalAt hlimEv hcall
  obtain ⟨st', hL, hKeepM, hKeep0⟩ := hloop
  have hall : vals.all chk =
      mo.audioEmitters.all (fun e => GlTF.validOptIdx e.source mo.audioSources.length) := by
    simp [vals, chk, List.all_map, Function.comp_def]
  have hloopEq : Gen.tg3__indices_ok_loop23 =
      .loop
        (.ite (.bin .lt (some IntTy.u32) (.var 1)
          (.load (.int IntTy.u32) (.field (.var 0) 240)))
          (.ite (.un .lnot IntTy.i32 (.call 19 [valExpr, limExpr]))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          .brk)
        (incStmt 1) := by
    dsimp [valExpr, limExpr, incStmt]; rfl
  refine ⟨st', ?_, hKeepM, hKeep0⟩
  rw [hloopEq]
  simpa [hall] using hL

theorem indices_loop24_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block) (thbase : Loc) (thblk : Block) (mo : Model)
    (h0 : loc 0 = some (.ptr mp mq))
    (h1 : loc 1 = some (.int IntTy.u32 0))
    (h4 : loc 4 = some (.int IntTy.u32 mo.bufferViews.length))
    (hm : m mp = some mblk) (hmblk : mq + 292 ≤ mblk.length)
    (hthptr : 0 < mo.thumbnails.length → List.take 8 (List.drop (mq + 280) mblk) =
      encodeLE 8 (ptrPack (.ptr thbase.b thbase.o)))
    (hthbase : thbase.Ok)
    (hthcount : List.take 4 (List.drop (mq + 288) mblk) =
      encodeLE 4 mo.thumbnails.length)
    (hth32 : mo.thumbnails.length < 4294967296)
    (himgcount : List.take 4 (List.drop (mq + 144) mblk) =
      encodeLE 4 mo.images.length)
    (himg32 : mo.images.length < 4294967296)
    (harr : I32FieldArrayAt m thbase thblk 4 0 mo.thumbnails) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop24
      (if mo.thumbnails.all (fun t => GlTF.validIdx t mo.images.length)
       then Outcome.normal
       else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 0 = loc 0 := by
  let valExpr : Expr :=
    .load (.int IntTy.i32)
      (.index (.load .ptr (.field (.var 0) 280)) (.var 1) 4)
  let limExpr : Expr := .load (.int IntTy.u32) (.field (.var 0) 144)
  let chk : Int32 → Bool := fun v => GlTF.validIdx v mo.images.length
  have hvalAt : ∀ (lc : Locals) (rr : Bool) i (hi : i < mo.thumbnails.length),
      lc 0 = some (.ptr mp mq) → lc 1 = some (.int IntTy.u32 i) →
      EvE Gen.prog ⟨lc, m, rr⟩ valExpr
        (.int IntTy.i32 (GlTF.wrap32 (mo.thumbnails[i]'hi))) := by
    intro lc rr i hi hlc0 hlc1
    have hbase : EvE Gen.prog ⟨lc, m, rr⟩
        (.load .ptr (.field (.var 0) 280)) (.ptr thbase.b thbase.o) :=
      evLoadPtrQ lc m rr 0 mp mq mblk hlc0 hm 280 thbase
        (by omega) hthbase (hthptr (by omega))
    have hbnd : thbase.o + i * 4 + 0 + 4 ≤ thblk.length := harr.hbnd i hi
    have hfield : List.take 4 (List.drop (thbase.o + i * 4 + 0) thblk) =
        encodeLE 4 (GlTF.wrap32 (mo.thumbnails[i]'hi)) := harr.hval i hi
    exact evLoadI32IndexDirect lc m rr
      (.load .ptr (.field (.var 0) 280)) thbase.b thbase.o 4 i 1
      (GlTF.wrap32 (mo.thumbnails[i]'hi)) thblk hbase hlc1 harr.hm
      (by omega) (t3_w32 (mo.thumbnails[i]'hi)) (by simpa using hfield)
  have hlimEv : ∀ (lc : Locals) (rr : Bool),
      lc 0 = some (.ptr mp mq) →
      lc 4 = some (.int IntTy.u32 mo.bufferViews.length) →
      EvE Gen.prog ⟨lc, m, rr⟩ limExpr (.int IntTy.u32 mo.images.length) := by
    intro lc rr hlc0 hlc4
    exact evFieldU32 lc m rr 0 mp mq mblk hlc0 hm 144 mo.images.length
      (by omega) himg32 himgcount
  have hcall : ∀ (lc : Locals) (rr : Bool) (vE lE : Expr) (ix : Int32),
      EvE Gen.prog ⟨lc, m, rr⟩ vE (.int IntTy.i32 (GlTF.wrap32 ix)) →
      EvE Gen.prog ⟨lc, m, rr⟩ lE (.int IntTy.u32 mo.images.length) →
      EvE Gen.prog ⟨lc, m, rr⟩ (.call 18 [vE, lE])
        (.int IntTy.i32 (if chk ix then 1 else 0)) := by
    intro lc rr vE lE ix hv hl
    exact evCallIdxOk lc m rr vE lE ix mo.images.length himg32 hv hl
  have hloop := idx_array_loop_exs (loc := loc) (m := m) (ro := ro)
    (mp := mp) (mq := mq) (mblk := mblk) (countOff := 288) (ptrOff := 280)
    (abase := thbase) (ablk := thblk) (stride := 4) (foff := 0)
    (vals := mo.thumbnails) (valExpr := valExpr) (limExpr := limExpr) (fid := 18)
    (chk := chk) (lim := mo.images.length) (lv4 := mo.bufferViews.length)
    h0 h1 h4 hm hthptr (by omega) hthbase hthcount (by omega)
    hth32 harr himg32 hvalAt hlimEv hcall
  obtain ⟨st', hL, hKeepM, hKeep0⟩ := hloop
  have hloopEq : Gen.tg3__indices_ok_loop24 =
      .loop
        (.ite (.bin .lt (some IntTy.u32) (.var 1)
          (.load (.int IntTy.u32) (.field (.var 0) 288)))
          (.ite (.un .lnot IntTy.i32 (.call 18 [valExpr, limExpr]))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          .brk)
        (incStmt 1) := by
    dsimp [valExpr, limExpr, incStmt]; rfl
  refine ⟨st', ?_, hKeepM, hKeep0⟩
  rw [hloopEq]
  simpa using hL



theorem local_array_loop_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (bl cl : Nat) (hblNe : bl ≠ cl)
    (bp bq : Nat) (bblk : Block)
    (countOff ptrOff : Nat)
    (abase : Loc) (ablk : Block)
    (stride foff : Nat) (vals : List Int32)
    (valExpr limExpr : Expr) (fid : Nat) (chk : Int32 → Bool)
    (lim : Nat) (Fix : Locals → Prop)
    (hbl : loc bl = some (.ptr bp bq))
    (hcl0 : loc cl = some (.int IntTy.u32 0))
    (hFixInit : Fix loc)
    (hmB : m bp = some bblk)
    (hptr : 0 < vals.length → List.take 8 (List.drop (bq + ptrOff) bblk) =
      encodeLE 8 (ptrPack (.ptr abase.b abase.o)))
    (hptrB : bq + ptrOff + 8 ≤ bblk.length)
    (habase : abase.Ok)
    (hcount : List.take 4 (List.drop (bq + countOff) bblk) =
      encodeLE 4 vals.length)
    (hcountB : bq + countOff + 4 ≤ bblk.length)
    (hcnt32 : vals.length < 4294967296)
    (harr : I32FieldArrayAt m abase ablk stride foff vals)
    (hlim32 : lim < 4294967296)
    (hFixStep : ∀ (lc : Locals) i,
      Fix lc → Fix (lc.upd cl (.int IntTy.u32 (i + 1))))
    (hvalAt : ∀ (lc : Locals) (rr : Bool) i (hi : i < vals.length),
      Fix lc → lc bl = some (.ptr bp bq) → lc cl = some (.int IntTy.u32 i) →
      EvE Gen.prog ⟨lc, m, rr⟩ valExpr
        (.int IntTy.i32 (GlTF.wrap32 (vals[i]'hi))))
    (hlimEv : ∀ (lc : Locals) (rr : Bool),
      Fix lc → lc bl = some (.ptr bp bq) →
      EvE Gen.prog ⟨lc, m, rr⟩ limExpr (.int IntTy.u32 lim))
    (hcall : ∀ (lc : Locals) (rr : Bool) (vE lE : Expr) (ix : Int32),
      EvE Gen.prog ⟨lc, m, rr⟩ vE (.int IntTy.i32 (GlTF.wrap32 ix)) →
      EvE Gen.prog ⟨lc, m, rr⟩ lE (.int IntTy.u32 lim) →
      EvE Gen.prog ⟨lc, m, rr⟩ (.call fid [vE, lE])
        (.int IntTy.i32 (if chk ix then 1 else 0))) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩
      (Stmt.loop
        (.ite (.bin .lt (some IntTy.u32) (.var cl)
          (.load (.int IntTy.u32) (.field (.var bl) countOff)))
          (.ite (.un .lnot IntTy.i32 (.call fid [valExpr, limExpr]))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          .brk)
        (incStmt cl))
      (if vals.all chk then Outcome.normal
       else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals bl = some (.ptr bp bq) ∧ Fix st'.locals ∧
      (∀ j, j ≠ cl → st'.locals j = loc j) ∧ st'.ro = ro := by
  let cond : Expr := .bin .lt (some IntTy.u32) (.var cl)
    (.load (.int IntTy.u32) (.field (.var bl) countOff))
  let body : Stmt :=
    .ite (.un .lnot IntTy.i32 (.call fid [valExpr, limExpr]))
      (.ret (some (.const (.int IntTy.i32 0)))) .skip
  let okAt : Nat → Bool := fun i =>
    match vals[i]? with
    | some v => chk v
    | none => true
  let Inv : Nat → State → Prop := fun i st =>
    st.mem = m ∧ Fix st.locals ∧
      st.locals bl = some (.ptr bp bq) ∧
      st.locals cl = some (.int IntTy.u32 i) ∧
      (∀ j, j ≠ cl → st.locals j = loc j) ∧ st.ro = ro
  let Keep : State → Prop := fun st =>
    st.mem = m ∧ st.locals bl = some (.ptr bp bq) ∧ Fix st.locals ∧
      (∀ j, j ≠ cl → st.locals j = loc j) ∧ st.ro = ro
  have hcond : ∀ i st, i ≤ vals.length → Inv i st →
      EvE Gen.prog st cond (boolVal (decide (i < vals.length))) := by
    intro i st hile hInv
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hfix, hbls, hcls, hframe, hro⟩
    dsimp at hmm hfix hbls hcls hro
    subst mm
    have hcnt : EvE Gen.prog ⟨lc, m, rr⟩
        (.load (.int IntTy.u32) (.field (.var bl) countOff))
        (.int IntTy.u32 vals.length) :=
      evFieldU32 lc m rr bl bp bq bblk hbls hmB countOff vals.length
        hcountB hcnt32 hcount
    exact EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := cl) hcls) hcnt
      (evalBin_lt_u32 i vals.length (by omega) hcnt32)
  have hok : ∀ i st, i < vals.length → Inv i st → okAt i = true →
      ∃ stB stS, ExS Gen.prog st body Outcome.normal stB ∧
        ExS Gen.prog stB (incStmt cl) Outcome.normal stS ∧ Inv (i + 1) stS := by
    intro i st hilt hInv hOk
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hfix, hbls, hcls, hframe, hro⟩
    dsimp at hmm hfix hbls hcls hro
    subst mm
    have hokV : chk (vals[i]'hilt) = true := by
      simpa [okAt, List.getElem?_eq_getElem hilt] using hOk
    have hvalE := hvalAt lc rr i hilt hfix hbls hcls
    have hlimE := hlimEv lc rr hfix hbls
    have hcallE := hcall lc rr valExpr limExpr (vals[i]'hilt) hvalE hlimE
    have hlnot := evLnotBool lc m rr _ _ (by simpa [boolVal] using hcallE)
    have htr : truthy (boolVal (!(chk (vals[i]'hilt)))) = .ok false := by
      simp [truthy_boolVal, hokV]
    have hite : ExS Gen.prog ⟨lc, m, rr⟩ body Outcome.normal ⟨lc, m, rr⟩ :=
      ExS.ite (a := _) (b := .skip) (bc := false) hlnot htr ExS.skip
    have hstep := incStep_exs cl lc m rr i (by omega) (by omega) hcls
    refine ⟨⟨lc, m, rr⟩, ⟨lc.upd cl (.int IntTy.u32 (i + 1)), m, rr⟩,
      hite, hstep, ?_⟩
    refine ⟨rfl, hFixStep lc i hfix, ?_, ?_, ?_, hro⟩
    · show (lc.upd cl (.int IntTy.u32 (i + 1))) bl = some (.ptr bp bq)
      rw [show (lc.upd cl (.int IntTy.u32 (i + 1))) bl = lc bl from by
        simp [Locals.upd, hblNe]]
      exact hbls
    · simp [Locals.upd]
    · intro j hj
      show (lc.upd cl (.int IntTy.u32 (i + 1))) j = loc j
      rw [show (lc.upd cl (.int IntTy.u32 (i + 1))) j = lc j from by
        simp [Locals.upd, hj]]
      exact hframe j hj
  have hfail : ∀ i st, i < vals.length → Inv i st → okAt i = false →
      ∃ stF, ExS Gen.prog st body
        (Outcome.ret (some (.int IntTy.i32 0))) stF ∧ Keep stF := by
    intro i st hilt hInv hOkF
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hfix, hbls, hcls, hframe, hro⟩
    dsimp at hmm hfix hbls hcls hro
    subst mm
    have hokF : chk (vals[i]'hilt) = false := by
      simpa [okAt, List.getElem?_eq_getElem hilt] using hOkF
    have hvalE := hvalAt lc rr i hilt hfix hbls hcls
    have hlimE := hlimEv lc rr hfix hbls
    have hcallE := hcall lc rr valExpr limExpr (vals[i]'hilt) hvalE hlimE
    have hlnot := evLnotBool lc m rr _ _ (by simpa [boolVal] using hcallE)
    have htr : truthy (boolVal (!(chk (vals[i]'hilt)))) = .ok true := by
      simp [truthy_boolVal, hokF]
    have hite : ExS Gen.prog ⟨lc, m, rr⟩ body
        (Outcome.ret (some (.int IntTy.i32 0))) ⟨lc, m, rr⟩ :=
      ExS.ite (a := _) (b := .skip) (bc := true) hlnot htr
        (ExS.ret (EvE.const (v := .int IntTy.i32 0)))
    exact ⟨⟨lc, m, rr⟩, hite, rfl, hbls, hfix, hframe, hro⟩
  have hkeep : ∀ i st, Inv i st → Keep st := by
    intro i st hInv; exact ⟨hInv.1, hInv.2.2.1, hInv.2.1, hInv.2.2.2.2.1, hInv.2.2.2.2.2⟩
  have hloop := loop_exs_gen Gen.prog vals.length cond body (incStmt cl)
    okAt Inv Keep hcond hok hfail hkeep 0 ⟨loc, m, ro⟩ (by omega)
    ⟨rfl, hFixInit, hbl, hcl0, fun j hj => by
      show loc j = loc j; rfl, rfl⟩
  obtain ⟨st', hL, hKeep⟩ := hloop
  have hrange : okRange okAt vals.length 0 = vals.all chk := by
    apply okRange_all
    intro i hi
    simp [okAt, List.getElem?_eq_getElem hi]
  refine ⟨st', ?_, hKeep.1, hKeep.2.1, hKeep.2.2.1, hKeep.2.2.2.1, hKeep.2.2.2.2⟩
  have hloopEq : (Stmt.loop
        (.ite (.bin .lt (some IntTy.u32) (.var cl)
          (.load (.int IntTy.u32) (.field (.var bl) countOff)))
          (.ite (.un .lnot IntTy.i32 (.call fid [valExpr, limExpr]))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          .brk)
        (incStmt cl)) = (Stmt.loop (.ite cond body .brk) (incStmt cl)) := by
    dsimp [cond, body]
  rw [hloopEq]
  simpa [hrange] using hL


theorem indices_loop2_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (pb po : Nat) (pblk : Block)
    (abase : Loc) (ablk : Block) (vals : List Int32) (nAcc : Nat)
    (h9 : loc 9 = some (.ptr pb po))
    (h3 : loc 3 = some (.int IntTy.u32 nAcc))
    (h10 : loc 10 = some (.int IntTy.u32 0))
    (hm : m pb = some pblk) (hbnd : po + 12 ≤ pblk.length)
    (hptr : 0 < vals.length → List.take 8 (List.drop (po + 0) pblk) =
      encodeLE 8 (ptrPack (.ptr abase.b abase.o)))
    (habase : abase.Ok)
    (hcount : List.take 4 (List.drop (po + 8) pblk) =
      encodeLE 4 vals.length)
    (hcnt32 : vals.length < 4294967296)
    (hnacc32 : nAcc < 4294967296)
    (harr : I32FieldArrayAt m abase ablk 24 16 vals) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop2
      (if vals.all (fun v => GlTF.validIdx v nAcc) then Outcome.normal
       else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 9 = some (.ptr pb po) ∧
      st'.locals 3 = some (.int IntTy.u32 nAcc) ∧
      (∀ j, j ≠ 10 → st'.locals j = loc j) ∧ st'.ro = ro := by
  let valExpr : Expr :=
    .load (.int IntTy.i32)
      (.field (.index (.load .ptr (.field (.var 9) 0)) (.var 10) 24) 16)
  let limExpr : Expr := .var 3
  let chk : Int32 → Bool := fun v => GlTF.validIdx v nAcc
  let Fix : Locals → Prop := fun lc =>
    lc 3 = some (.int IntTy.u32 nAcc)
  have hvalAt : ∀ (lc : Locals) (rr : Bool) i (hi : i < vals.length),
      Fix lc → lc 9 = some (.ptr pb po) →
      lc 10 = some (.int IntTy.u32 i) →
      EvE Gen.prog ⟨lc, m, rr⟩ valExpr
        (.int IntTy.i32 (GlTF.wrap32 (vals[i]'hi))) := by
    intro lc rr i hi hfix hbl hcl
    have hbase : EvE Gen.prog ⟨lc, m, rr⟩
        (.load .ptr (.field (.var 9) 0)) (.ptr abase.b abase.o) :=
      evLoadPtrQ lc m rr 9 pb po pblk hbl hm 0 abase
        (by omega) habase (hptr (by omega))
    exact evLoadI32IndexField lc m rr
      (.load .ptr (.field (.var 9) 0)) abase.b abase.o 24 16 i 10
      (GlTF.wrap32 (vals[i]'hi)) ablk hbase hcl harr.hm
      (by have := harr.hbnd i hi; omega) (t3_w32 (vals[i]'hi))
      (by simpa using harr.hval i hi)
  have hlimEv : ∀ (lc : Locals) (rr : Bool),
      Fix lc → lc 9 = some (.ptr pb po) →
      EvE Gen.prog ⟨lc, m, rr⟩ limExpr (.int IntTy.u32 nAcc) := by
    intro lc rr hfix hbl
    exact EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 3) hfix
  have hcall : ∀ (lc : Locals) (rr : Bool) (vE lE : Expr) (ix : Int32),
      EvE Gen.prog ⟨lc, m, rr⟩ vE (.int IntTy.i32 (GlTF.wrap32 ix)) →
      EvE Gen.prog ⟨lc, m, rr⟩ lE (.int IntTy.u32 nAcc) →
      EvE Gen.prog ⟨lc, m, rr⟩ (.call 18 [vE, lE])
        (.int IntTy.i32 (if chk ix then 1 else 0)) := by
    intro lc rr vE lE ix hv hl
    exact evCallIdxOk lc m rr vE lE ix nAcc hnacc32 hv hl
  have hFixStep : ∀ (lc : Locals) i,
      Fix lc → Fix (lc.upd 10 (.int IntTy.u32 (i + 1))) := by
    intro lc i hfix
    show (lc.upd 10 (.int IntTy.u32 (i + 1))) 3 = some (.int IntTy.u32 nAcc)
    rw [show (lc.upd 10 (.int IntTy.u32 (i + 1))) 3 = lc 3 from by simp [Locals.upd]]
    exact hfix
  have hloop := local_array_loop_exs (loc := loc) (m := m) (ro := ro)
    (bl := 9) (cl := 10) (by decide) (bp := pb) (bq := po) (bblk := pblk)
    (countOff := 8) (ptrOff := 0) (abase := abase) (ablk := ablk)
    (stride := 24) (foff := 16) (vals := vals)
    (valExpr := valExpr) (limExpr := limExpr) (fid := 18) (chk := chk)
    (lim := nAcc) (Fix := Fix) h9 h10 (by simpa [Fix] using h3) hm
    hptr (by omega) habase hcount (by omega) hcnt32 harr hnacc32 hFixStep
    hvalAt hlimEv hcall
  obtain ⟨st', hL, hMem, hBl, hFix', hFrame', hRo'⟩ := hloop
  have h3' : st'.locals 3 = some (.int IntTy.u32 nAcc) := hFix'
  have hloopEq : Gen.tg3__indices_ok_loop2 =
      .loop
        (.ite (.bin .lt (some IntTy.u32) (.var 10)
          (.load (.int IntTy.u32) (.field (.var 9) 8)))
          (.ite (.un .lnot IntTy.i32 (.call 18 [valExpr, limExpr]))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          .brk)
        (incStmt 10) := by
    dsimp [valExpr, limExpr, incStmt]; rfl
  refine ⟨st', ?_, hMem, hBl, h3', hFrame', hRo'⟩
  rw [hloopEq]
  simpa using hL


theorem indices_loop7_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (bp bq : Nat) (blk : Block)
    (abase : Loc) (ablk : Block) (vals : List Int32) (limv : Nat)
    (hBl : loc 14 = some (.ptr bp bq))
    (hCl : loc 15 = some (.int IntTy.u32 0))
    (hLim : loc 5 = some (.int IntTy.u32 limv))
    (hm : m bp = some blk) (hbnd : bq + 64 + 4 ≤ blk.length)
    (hptr0 : 56 + 8 ≤ blk.length)
    (hptr : 0 < vals.length → List.take 8 (List.drop (bq + 56) blk) =
      encodeLE 8 (ptrPack (.ptr abase.b abase.o)))
    (habase : abase.Ok)
    (hcount : List.take 4 (List.drop (bq + 64) blk) =
      encodeLE 4 vals.length)
    (hcnt32 : vals.length < 4294967296)
    (hlim32 : limv < 4294967296)
    (harr : I32FieldArrayAt m abase ablk 4 0 vals) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop7
      (if vals.all (fun v => GlTF.validIdx v limv) then Outcome.normal
       else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 14 = some (.ptr bp bq) ∧
      st'.locals 5 = some (.int IntTy.u32 limv) ∧
      (∀ j, j ≠ 15 → st'.locals j = loc j) ∧ st'.ro = ro := by
  let valExpr : Expr :=
    .load (.int IntTy.i32)
      (.index (.load .ptr (.field (.var 14) 56)) (.var 15) 4)
  let limExpr : Expr := .var 5
  let chk : Int32 → Bool := fun v => GlTF.validIdx v limv
  let Fix : Locals → Prop := fun lc =>
    lc 5 = some (.int IntTy.u32 limv)
  have hvalAt : ∀ (lc : Locals) (rr : Bool) i (hi : i < vals.length),
      Fix lc → lc 14 = some (.ptr bp bq) →
      lc 15 = some (.int IntTy.u32 i) →
      EvE Gen.prog ⟨lc, m, rr⟩ valExpr
        (.int IntTy.i32 (GlTF.wrap32 (vals[i]'hi))) := by
    intro lc rr i hi hfix hbl hcl
    have hbase : EvE Gen.prog ⟨lc, m, rr⟩
        (.load .ptr (.field (.var 14) 56)) (.ptr abase.b abase.o) :=
      evLoadPtrQ lc m rr 14 bp bq blk hbl hm 56 abase
        (by omega) habase (hptr (by omega))
    have hdirect : EvE Gen.prog ⟨lc, m, rr⟩
        (.load (.int IntTy.i32)
          (.index (.load .ptr (.field (.var 14) 56)) (.var 15) 4))
        (.int IntTy.i32 (GlTF.wrap32 (vals[i]'hi))) :=
      evLoadI32IndexDirect lc m rr
        (.load .ptr (.field (.var 14) 56)) abase.b abase.o 4 i 15
        (GlTF.wrap32 (vals[i]'hi)) ablk hbase hcl harr.hm
        (by have := harr.hbnd i hi; omega) (t3_w32 (vals[i]'hi))
        (by simpa using harr.hval i hi)
    exact hdirect
  have hlimEv : ∀ (lc : Locals) (rr : Bool),
      Fix lc → lc 14 = some (.ptr bp bq) →
      EvE Gen.prog ⟨lc, m, rr⟩ limExpr (.int IntTy.u32 limv) := by
    intro lc rr hfix hbl
    exact EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 5) hfix
  have hcall : ∀ (lc : Locals) (rr : Bool) (vE lE : Expr) (ix : Int32),
      EvE Gen.prog ⟨lc, m, rr⟩ vE (.int IntTy.i32 (GlTF.wrap32 ix)) →
      EvE Gen.prog ⟨lc, m, rr⟩ lE (.int IntTy.u32 limv) →
      EvE Gen.prog ⟨lc, m, rr⟩ (.call 18 [vE, lE])
        (.int IntTy.i32 (if chk ix then 1 else 0)) := by
    intro lc rr vE lE ix hv hl
    exact evCallIdxOk lc m rr vE lE ix limv hlim32 hv hl
  have hFixStep : ∀ (lc : Locals) i,
      Fix lc → Fix (lc.upd 15 (.int IntTy.u32 (i + 1))) := by
    intro lc i hfix
    show (lc.upd 15 (.int IntTy.u32 (i + 1))) 5 = some (.int IntTy.u32 limv)
    rw [show (lc.upd 15 (.int IntTy.u32 (i + 1))) 5 = lc 5 from by simp [Locals.upd]]
    exact hfix
  have hloop := local_array_loop_exs (loc := loc) (m := m) (ro := ro)
    (bl := 14) (cl := 15) (by decide) (bp := bp) (bq := bq) (bblk := blk)
    (countOff := 64) (ptrOff := 56) (abase := abase) (ablk := ablk)
    (stride := 4) (foff := 0) (vals := vals)
    (valExpr := valExpr) (limExpr := limExpr) (fid := 18) (chk := chk)
    (lim := limv) (Fix := Fix) hBl hCl (by simpa [Fix] using hLim) hm
    hptr (by omega) habase hcount (by omega) hcnt32 harr hlim32 hFixStep
    hvalAt hlimEv hcall
  obtain ⟨st', hL, hMem, hBl', hFix', hFrame', hRo'⟩ := hloop
  have hLim' : st'.locals 5 = some (.int IntTy.u32 limv) := hFix'
  have hloopEq : Gen.tg3__indices_ok_loop7 =
      .loop
        (.ite (.bin .lt (some IntTy.u32) (.var 15)
          (.load (.int IntTy.u32) (.field (.var 14) 64)))
          (.ite (.un .lnot IntTy.i32 (.call 18 [valExpr, limExpr]))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          .brk)
        (incStmt 15) := by
    dsimp [valExpr, limExpr, incStmt]; rfl
  refine ⟨st', ?_, hMem, hBl', hLim', hFrame', hRo'⟩
  rw [hloopEq]
  simpa using hL


theorem indices_loop8_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (bp bq : Nat) (blk : Block)
    (abase : Loc) (ablk : Block) (vals : List Int32) (limv : Nat)
    (hBl : loc 14 = some (.ptr bp bq))
    (hCl : loc 15 = some (.int IntTy.u32 0))
    (hLim : loc 5 = some (.int IntTy.u32 limv))
    (hm : m bp = some blk) (hbnd : bq + 48 + 4 ≤ blk.length)
    (hptr0 : 40 + 8 ≤ blk.length)
    (hptr : 0 < vals.length → List.take 8 (List.drop (bq + 40) blk) =
      encodeLE 8 (ptrPack (.ptr abase.b abase.o)))
    (habase : abase.Ok)
    (hcount : List.take 4 (List.drop (bq + 48) blk) =
      encodeLE 4 vals.length)
    (hcnt32 : vals.length < 4294967296)
    (hlim32 : limv < 4294967296)
    (harr : I32FieldArrayAt m abase ablk 4 0 vals) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop8
      (if vals.all (fun v => GlTF.validIdx v limv) then Outcome.normal
       else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 14 = some (.ptr bp bq) ∧
      st'.locals 5 = some (.int IntTy.u32 limv) ∧
      (∀ j, j ≠ 15 → st'.locals j = loc j) ∧ st'.ro = ro := by
  let valExpr : Expr :=
    .load (.int IntTy.i32)
      (.index (.load .ptr (.field (.var 14) 40)) (.var 15) 4)
  let limExpr : Expr := .var 5
  let chk : Int32 → Bool := fun v => GlTF.validIdx v limv
  let Fix : Locals → Prop := fun lc =>
    lc 5 = some (.int IntTy.u32 limv)
  have hvalAt : ∀ (lc : Locals) (rr : Bool) i (hi : i < vals.length),
      Fix lc → lc 14 = some (.ptr bp bq) →
      lc 15 = some (.int IntTy.u32 i) →
      EvE Gen.prog ⟨lc, m, rr⟩ valExpr
        (.int IntTy.i32 (GlTF.wrap32 (vals[i]'hi))) := by
    intro lc rr i hi hfix hbl hcl
    have hbase : EvE Gen.prog ⟨lc, m, rr⟩
        (.load .ptr (.field (.var 14) 40)) (.ptr abase.b abase.o) :=
      evLoadPtrQ lc m rr 14 bp bq blk hbl hm 40 abase
        (by omega) habase (hptr (by omega))
    have hdirect : EvE Gen.prog ⟨lc, m, rr⟩
        (.load (.int IntTy.i32)
          (.index (.load .ptr (.field (.var 14) 40)) (.var 15) 4))
        (.int IntTy.i32 (GlTF.wrap32 (vals[i]'hi))) :=
      evLoadI32IndexDirect lc m rr
        (.load .ptr (.field (.var 14) 40)) abase.b abase.o 4 i 15
        (GlTF.wrap32 (vals[i]'hi)) ablk hbase hcl harr.hm
        (by have := harr.hbnd i hi; omega) (t3_w32 (vals[i]'hi))
        (by simpa using harr.hval i hi)
    exact hdirect
  have hlimEv : ∀ (lc : Locals) (rr : Bool),
      Fix lc → lc 14 = some (.ptr bp bq) →
      EvE Gen.prog ⟨lc, m, rr⟩ limExpr (.int IntTy.u32 limv) := by
    intro lc rr hfix hbl
    exact EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 5) hfix
  have hcall : ∀ (lc : Locals) (rr : Bool) (vE lE : Expr) (ix : Int32),
      EvE Gen.prog ⟨lc, m, rr⟩ vE (.int IntTy.i32 (GlTF.wrap32 ix)) →
      EvE Gen.prog ⟨lc, m, rr⟩ lE (.int IntTy.u32 limv) →
      EvE Gen.prog ⟨lc, m, rr⟩ (.call 18 [vE, lE])
        (.int IntTy.i32 (if chk ix then 1 else 0)) := by
    intro lc rr vE lE ix hv hl
    exact evCallIdxOk lc m rr vE lE ix limv hlim32 hv hl
  have hFixStep : ∀ (lc : Locals) i,
      Fix lc → Fix (lc.upd 15 (.int IntTy.u32 (i + 1))) := by
    intro lc i hfix
    show (lc.upd 15 (.int IntTy.u32 (i + 1))) 5 = some (.int IntTy.u32 limv)
    rw [show (lc.upd 15 (.int IntTy.u32 (i + 1))) 5 = lc 5 from by simp [Locals.upd]]
    exact hfix
  have hloop := local_array_loop_exs (loc := loc) (m := m) (ro := ro)
    (bl := 14) (cl := 15) (by decide) (bp := bp) (bq := bq) (bblk := blk)
    (countOff := 48) (ptrOff := 40) (abase := abase) (ablk := ablk)
    (stride := 4) (foff := 0) (vals := vals)
    (valExpr := valExpr) (limExpr := limExpr) (fid := 18) (chk := chk)
    (lim := limv) (Fix := Fix) hBl hCl (by simpa [Fix] using hLim) hm
    hptr (by omega) habase hcount (by omega) hcnt32 harr hlim32 hFixStep
    hvalAt hlimEv hcall
  obtain ⟨st', hL, hMem, hBl', hFix', hFrame', hRo'⟩ := hloop
  have hLim' : st'.locals 5 = some (.int IntTy.u32 limv) := hFix'
  have hloopEq : Gen.tg3__indices_ok_loop8 =
      .loop
        (.ite (.bin .lt (some IntTy.u32) (.var 15)
          (.load (.int IntTy.u32) (.field (.var 14) 48)))
          (.ite (.un .lnot IntTy.i32 (.call 18 [valExpr, limExpr]))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          .brk)
        (incStmt 15) := by
    dsimp [valExpr, limExpr, incStmt]; rfl
  refine ⟨st', ?_, hMem, hBl', hLim', hFrame', hRo'⟩
  rw [hloopEq]
  simpa using hL


theorem indices_loop12_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (bp bq : Nat) (blk : Block)
    (abase : Loc) (ablk : Block) (vals : List Int32) (limv : Nat)
    (hBl : loc 16 = some (.ptr bp bq))
    (hCl : loc 17 = some (.int IntTy.u32 0))
    (hLim : loc 5 = some (.int IntTy.u32 limv))
    (hm : m bp = some blk) (hbnd : bq + 32 + 4 ≤ blk.length)
    (hptr0 : 24 + 8 ≤ blk.length)
    (hptr : 0 < vals.length → List.take 8 (List.drop (bq + 24) blk) =
      encodeLE 8 (ptrPack (.ptr abase.b abase.o)))
    (habase : abase.Ok)
    (hcount : List.take 4 (List.drop (bq + 32) blk) =
      encodeLE 4 vals.length)
    (hcnt32 : vals.length < 4294967296)
    (hlim32 : limv < 4294967296)
    (harr : I32FieldArrayAt m abase ablk 4 0 vals) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop12
      (if vals.all (fun v => GlTF.validIdx v limv) then Outcome.normal
       else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 16 = some (.ptr bp bq) ∧
      st'.locals 5 = some (.int IntTy.u32 limv) ∧
      (∀ j, j ≠ 17 → st'.locals j = loc j) ∧ st'.ro = ro := by
  let valExpr : Expr :=
    .load (.int IntTy.i32)
      (.index (.load .ptr (.field (.var 16) 24)) (.var 17) 4)
  let limExpr : Expr := .var 5
  let chk : Int32 → Bool := fun v => GlTF.validIdx v limv
  let Fix : Locals → Prop := fun lc =>
    lc 5 = some (.int IntTy.u32 limv)
  have hvalAt : ∀ (lc : Locals) (rr : Bool) i (hi : i < vals.length),
      Fix lc → lc 16 = some (.ptr bp bq) →
      lc 17 = some (.int IntTy.u32 i) →
      EvE Gen.prog ⟨lc, m, rr⟩ valExpr
        (.int IntTy.i32 (GlTF.wrap32 (vals[i]'hi))) := by
    intro lc rr i hi hfix hbl hcl
    have hbase : EvE Gen.prog ⟨lc, m, rr⟩
        (.load .ptr (.field (.var 16) 24)) (.ptr abase.b abase.o) :=
      evLoadPtrQ lc m rr 16 bp bq blk hbl hm 24 abase
        (by omega) habase (hptr (by omega))
    have hdirect : EvE Gen.prog ⟨lc, m, rr⟩
        (.load (.int IntTy.i32)
          (.index (.load .ptr (.field (.var 16) 24)) (.var 17) 4))
        (.int IntTy.i32 (GlTF.wrap32 (vals[i]'hi))) :=
      evLoadI32IndexDirect lc m rr
        (.load .ptr (.field (.var 16) 24)) abase.b abase.o 4 i 17
        (GlTF.wrap32 (vals[i]'hi)) ablk hbase hcl harr.hm
        (by have := harr.hbnd i hi; omega) (t3_w32 (vals[i]'hi))
        (by simpa using harr.hval i hi)
    exact hdirect
  have hlimEv : ∀ (lc : Locals) (rr : Bool),
      Fix lc → lc 16 = some (.ptr bp bq) →
      EvE Gen.prog ⟨lc, m, rr⟩ limExpr (.int IntTy.u32 limv) := by
    intro lc rr hfix hbl
    exact EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 5) hfix
  have hcall : ∀ (lc : Locals) (rr : Bool) (vE lE : Expr) (ix : Int32),
      EvE Gen.prog ⟨lc, m, rr⟩ vE (.int IntTy.i32 (GlTF.wrap32 ix)) →
      EvE Gen.prog ⟨lc, m, rr⟩ lE (.int IntTy.u32 limv) →
      EvE Gen.prog ⟨lc, m, rr⟩ (.call 18 [vE, lE])
        (.int IntTy.i32 (if chk ix then 1 else 0)) := by
    intro lc rr vE lE ix hv hl
    exact evCallIdxOk lc m rr vE lE ix limv hlim32 hv hl
  have hFixStep : ∀ (lc : Locals) i,
      Fix lc → Fix (lc.upd 17 (.int IntTy.u32 (i + 1))) := by
    intro lc i hfix
    show (lc.upd 17 (.int IntTy.u32 (i + 1))) 5 = some (.int IntTy.u32 limv)
    rw [show (lc.upd 17 (.int IntTy.u32 (i + 1))) 5 = lc 5 from by simp [Locals.upd]]
    exact hfix
  have hloop := local_array_loop_exs (loc := loc) (m := m) (ro := ro)
    (bl := 16) (cl := 17) (by decide) (bp := bp) (bq := bq) (bblk := blk)
    (countOff := 32) (ptrOff := 24) (abase := abase) (ablk := ablk)
    (stride := 4) (foff := 0) (vals := vals)
    (valExpr := valExpr) (limExpr := limExpr) (fid := 18) (chk := chk)
    (lim := limv) (Fix := Fix) hBl hCl (by simpa [Fix] using hLim) hm
    hptr (by omega) habase hcount (by omega) hcnt32 harr hlim32 hFixStep
    hvalAt hlimEv hcall
  obtain ⟨st', hL, hMem, hBl', hFix', hFrame', hRo'⟩ := hloop
  have hLim' : st'.locals 5 = some (.int IntTy.u32 limv) := hFix'
  have hloopEq : Gen.tg3__indices_ok_loop12 =
      .loop
        (.ite (.bin .lt (some IntTy.u32) (.var 17)
          (.load (.int IntTy.u32) (.field (.var 16) 32)))
          (.ite (.un .lnot IntTy.i32 (.call 18 [valExpr, limExpr]))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          .brk)
        (incStmt 17) := by
    dsimp [valExpr, limExpr, incStmt]; rfl
  refine ⟨st', ?_, hMem, hBl', hLim', hFrame', hRo'⟩
  rw [hloopEq]
  simpa using hL


theorem indices_loop17_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (bp bq : Nat) (blk : Block)
    (abase : Loc) (ablk : Block) (vals : List Int32) (limv : Nat)
    (hBl : loc 20 = some (.ptr bp bq))
    (hCl : loc 21 = some (.int IntTy.u32 0))
    (hLim : loc 5 = some (.int IntTy.u32 limv))
    (hm : m bp = some blk) (hbnd : bq + 24 + 4 ≤ blk.length)
    (hptr0 : 16 + 8 ≤ blk.length)
    (hptr : 0 < vals.length → List.take 8 (List.drop (bq + 16) blk) =
      encodeLE 8 (ptrPack (.ptr abase.b abase.o)))
    (habase : abase.Ok)
    (hcount : List.take 4 (List.drop (bq + 24) blk) =
      encodeLE 4 vals.length)
    (hcnt32 : vals.length < 4294967296)
    (hlim32 : limv < 4294967296)
    (harr : I32FieldArrayAt m abase ablk 4 0 vals) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop17
      (if vals.all (fun v => GlTF.validIdx v limv) then Outcome.normal
       else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 20 = some (.ptr bp bq) ∧
      st'.locals 5 = some (.int IntTy.u32 limv) ∧
      (∀ j, j ≠ 21 → st'.locals j = loc j) ∧ st'.ro = ro := by
  let valExpr : Expr :=
    .load (.int IntTy.i32)
      (.index (.load .ptr (.field (.var 20) 16)) (.var 21) 4)
  let limExpr : Expr := .var 5
  let chk : Int32 → Bool := fun v => GlTF.validIdx v limv
  let Fix : Locals → Prop := fun lc =>
    lc 5 = some (.int IntTy.u32 limv)
  have hvalAt : ∀ (lc : Locals) (rr : Bool) i (hi : i < vals.length),
      Fix lc → lc 20 = some (.ptr bp bq) →
      lc 21 = some (.int IntTy.u32 i) →
      EvE Gen.prog ⟨lc, m, rr⟩ valExpr
        (.int IntTy.i32 (GlTF.wrap32 (vals[i]'hi))) := by
    intro lc rr i hi hfix hbl hcl
    have hbase : EvE Gen.prog ⟨lc, m, rr⟩
        (.load .ptr (.field (.var 20) 16)) (.ptr abase.b abase.o) :=
      evLoadPtrQ lc m rr 20 bp bq blk hbl hm 16 abase
        (by omega) habase (hptr (by omega))
    have hdirect : EvE Gen.prog ⟨lc, m, rr⟩
        (.load (.int IntTy.i32)
          (.index (.load .ptr (.field (.var 20) 16)) (.var 21) 4))
        (.int IntTy.i32 (GlTF.wrap32 (vals[i]'hi))) :=
      evLoadI32IndexDirect lc m rr
        (.load .ptr (.field (.var 20) 16)) abase.b abase.o 4 i 21
        (GlTF.wrap32 (vals[i]'hi)) ablk hbase hcl harr.hm
        (by have := harr.hbnd i hi; omega) (t3_w32 (vals[i]'hi))
        (by simpa using harr.hval i hi)
    exact hdirect
  have hlimEv : ∀ (lc : Locals) (rr : Bool),
      Fix lc → lc 20 = some (.ptr bp bq) →
      EvE Gen.prog ⟨lc, m, rr⟩ limExpr (.int IntTy.u32 limv) := by
    intro lc rr hfix hbl
    exact EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 5) hfix
  have hcall : ∀ (lc : Locals) (rr : Bool) (vE lE : Expr) (ix : Int32),
      EvE Gen.prog ⟨lc, m, rr⟩ vE (.int IntTy.i32 (GlTF.wrap32 ix)) →
      EvE Gen.prog ⟨lc, m, rr⟩ lE (.int IntTy.u32 limv) →
      EvE Gen.prog ⟨lc, m, rr⟩ (.call 18 [vE, lE])
        (.int IntTy.i32 (if chk ix then 1 else 0)) := by
    intro lc rr vE lE ix hv hl
    exact evCallIdxOk lc m rr vE lE ix limv hlim32 hv hl
  have hFixStep : ∀ (lc : Locals) i,
      Fix lc → Fix (lc.upd 21 (.int IntTy.u32 (i + 1))) := by
    intro lc i hfix
    show (lc.upd 21 (.int IntTy.u32 (i + 1))) 5 = some (.int IntTy.u32 limv)
    rw [show (lc.upd 21 (.int IntTy.u32 (i + 1))) 5 = lc 5 from by simp [Locals.upd]]
    exact hfix
  have hloop := local_array_loop_exs (loc := loc) (m := m) (ro := ro)
    (bl := 20) (cl := 21) (by decide) (bp := bp) (bq := bq) (bblk := blk)
    (countOff := 24) (ptrOff := 16) (abase := abase) (ablk := ablk)
    (stride := 4) (foff := 0) (vals := vals)
    (valExpr := valExpr) (limExpr := limExpr) (fid := 18) (chk := chk)
    (lim := limv) (Fix := Fix) hBl hCl (by simpa [Fix] using hLim) hm
    hptr (by omega) habase hcount (by omega) hcnt32 harr hlim32 hFixStep
    hvalAt hlimEv hcall
  obtain ⟨st', hL, hMem, hBl', hFix', hFrame', hRo'⟩ := hloop
  have hLim' : st'.locals 5 = some (.int IntTy.u32 limv) := hFix'
  have hloopEq : Gen.tg3__indices_ok_loop17 =
      .loop
        (.ite (.bin .lt (some IntTy.u32) (.var 21)
          (.load (.int IntTy.u32) (.field (.var 20) 24)))
          (.ite (.un .lnot IntTy.i32 (.call 18 [valExpr, limExpr]))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          .brk)
        (incStmt 21) := by
    dsimp [valExpr, limExpr, incStmt]; rfl
  refine ⟨st', ?_, hMem, hBl', hLim', hFrame', hRo'⟩
  rw [hloopEq]
  simpa using hL


theorem indices_loop18_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block)
    (bp bq : Nat) (blk : Block)
    (abase : Loc) (ablk : Block) (vals : List Int32) (limv : Nat)
    (h0 : loc 0 = some (.ptr mp mq))
    (hBl : loc 20 = some (.ptr bp bq))
    (hCl : loc 21 = some (.int IntTy.u32 0))
    (hm : m mp = some mblk) (hmblk : mq + 240 + 4 ≤ mblk.length)
    (hLimField : List.take 4 (List.drop (mq + 240) mblk) =
      encodeLE 4 limv)
    (hLim32 : limv < 4294967296)
    (hStructM : m bp = some blk) (hStructB : bq + 40 + 4 ≤ blk.length)
    (hptr : 0 < vals.length → List.take 8 (List.drop (bq + 32) blk) =
      encodeLE 8 (ptrPack (.ptr abase.b abase.o)))
    (habase : abase.Ok)
    (hcount : List.take 4 (List.drop (bq + 40) blk) =
      encodeLE 4 vals.length)
    (hcnt32 : vals.length < 4294967296)
    (harr : I32FieldArrayAt m abase ablk 4 0 vals) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop18
      (if vals.all (fun v => GlTF.validIdx v limv) then Outcome.normal
       else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 20 = some (.ptr bp bq) ∧
      st'.locals 0 = some (.ptr mp mq) ∧
      (∀ j, j ≠ 21 → st'.locals j = loc j) ∧ st'.ro = ro := by
  let valExpr : Expr :=
    .load (.int IntTy.i32)
      (.index (.load .ptr (.field (.var 20) 32)) (.var 21) 4)
  let limExpr : Expr := .load (.int IntTy.u32) (.field (.var 0) 240)
  let chk : Int32 → Bool := fun v => GlTF.validIdx v limv
  let Fix : Locals → Prop := fun lc =>
    lc 0 = some (.ptr mp mq)
  have hvalAt : ∀ (lc : Locals) (rr : Bool) i (hi : i < vals.length),
      Fix lc → lc 20 = some (.ptr bp bq) →
      lc 21 = some (.int IntTy.u32 i) →
      EvE Gen.prog ⟨lc, m, rr⟩ valExpr
        (.int IntTy.i32 (GlTF.wrap32 (vals[i]'hi))) := by
    intro lc rr i hi hfix hbl hcl
    have hbase : EvE Gen.prog ⟨lc, m, rr⟩
        (.load .ptr (.field (.var 20) 32)) (.ptr abase.b abase.o) :=
      evLoadPtrQ lc m rr 20 bp bq blk hbl hStructM 32 abase
        (by omega) habase (hptr (by omega))
    exact evLoadI32IndexDirect lc m rr
      (.load .ptr (.field (.var 20) 32)) abase.b abase.o 4 i 21
      (GlTF.wrap32 (vals[i]'hi)) ablk hbase hcl harr.hm
      (by have := harr.hbnd i hi; omega) (t3_w32 (vals[i]'hi))
      (by simpa using harr.hval i hi)
  have hlimEv : ∀ (lc : Locals) (rr : Bool),
      Fix lc → lc 20 = some (.ptr bp bq) →
      EvE Gen.prog ⟨lc, m, rr⟩ limExpr (.int IntTy.u32 limv) := by
    intro lc rr hfix hbl
    exact evFieldU32 lc m rr 0 mp mq mblk hfix hm 240 limv
      (by omega) hLim32 hLimField
  have hcall : ∀ (lc : Locals) (rr : Bool) (vE lE : Expr) (ix : Int32),
      EvE Gen.prog ⟨lc, m, rr⟩ vE (.int IntTy.i32 (GlTF.wrap32 ix)) →
      EvE Gen.prog ⟨lc, m, rr⟩ lE (.int IntTy.u32 limv) →
      EvE Gen.prog ⟨lc, m, rr⟩ (.call 18 [vE, lE])
        (.int IntTy.i32 (if chk ix then 1 else 0)) := by
    intro lc rr vE lE ix hv hl
    exact evCallIdxOk lc m rr vE lE ix limv hLim32 hv hl
  have hFixStep : ∀ (lc : Locals) i,
      Fix lc → Fix (lc.upd 21 (.int IntTy.u32 (i + 1))) := by
    intro lc i hfix
    show (lc.upd 21 (.int IntTy.u32 (i + 1))) 0 = some (.ptr mp mq)
    rw [show (lc.upd 21 (.int IntTy.u32 (i + 1))) 0 = lc 0 from by simp [Locals.upd]]
    exact hfix
  have hloop := local_array_loop_exs (loc := loc) (m := m) (ro := ro)
    (bl := 20) (cl := 21) (by decide) (bp := bp) (bq := bq) (bblk := blk)
    (countOff := 40) (ptrOff := 32) (abase := abase) (ablk := ablk)
    (stride := 4) (foff := 0) (vals := vals)
    (valExpr := valExpr) (limExpr := limExpr) (fid := 18) (chk := chk)
    (lim := limv) (Fix := Fix) hBl hCl (by simpa [Fix] using h0) hStructM
    hptr (by omega) habase hcount (by omega) hcnt32 harr hLim32 hFixStep
    hvalAt hlimEv hcall
  obtain ⟨st', hL, hMem, hBl', hFix', hFrame', hRo'⟩ := hloop
  have hloopEq : Gen.tg3__indices_ok_loop18 =
      .loop
        (.ite (.bin .lt (some IntTy.u32) (.var 21)
          (.load (.int IntTy.u32) (.field (.var 20) 40)))
          (.ite (.un .lnot IntTy.i32 (.call 18 [valExpr, limExpr]))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          .brk)
        (incStmt 21) := by
    dsimp [valExpr, limExpr, incStmt]; rfl
  refine ⟨st', ?_, hMem, hBl', hFix', hFrame', hRo'⟩
  rw [hloopEq]
  simpa using hL


theorem indices_loop20_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block)
    (bp bq : Nat) (blk : Block)
    (abase : Loc) (ablk : Block) (vals : List Int32) (limv : Nat)
    (h0 : loc 0 = some (.ptr mp mq))
    (hBl : loc 22 = some (.ptr bp bq))
    (hCl : loc 23 = some (.int IntTy.u32 0))
    (hm : m mp = some mblk) (hmblk : mq + 80 + 4 ≤ mblk.length)
    (hLimField : List.take 4 (List.drop (mq + 80) mblk) =
      encodeLE 4 limv)
    (hLim32 : limv < 4294967296)
    (hStructM : m bp = some blk) (hStructB : bq + 80 + 4 ≤ blk.length)
    (hptr : 0 < vals.length → List.take 8 (List.drop (bq + 72) blk) =
      encodeLE 8 (ptrPack (.ptr abase.b abase.o)))
    (habase : abase.Ok)
    (hcount : List.take 4 (List.drop (bq + 80) blk) =
      encodeLE 4 vals.length)
    (hcnt32 : vals.length < 4294967296)
    (harr : I32FieldArrayAt m abase ablk 4 0 vals) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop20
      (if vals.all (fun v => GlTF.validIdx v limv) then Outcome.normal
       else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 22 = some (.ptr bp bq) ∧
      st'.locals 0 = some (.ptr mp mq) ∧
      (∀ j, j ≠ 23 → st'.locals j = loc j) ∧ st'.ro = ro := by
  let valExpr : Expr :=
    .load (.int IntTy.i32)
      (.index (.load .ptr (.field (.var 22) 72)) (.var 23) 4)
  let limExpr : Expr := .load (.int IntTy.u32) (.field (.var 0) 80)
  let chk : Int32 → Bool := fun v => GlTF.validIdx v limv
  let Fix : Locals → Prop := fun lc =>
    lc 0 = some (.ptr mp mq)
  have hvalAt : ∀ (lc : Locals) (rr : Bool) i (hi : i < vals.length),
      Fix lc → lc 22 = some (.ptr bp bq) →
      lc 23 = some (.int IntTy.u32 i) →
      EvE Gen.prog ⟨lc, m, rr⟩ valExpr
        (.int IntTy.i32 (GlTF.wrap32 (vals[i]'hi))) := by
    intro lc rr i hi hfix hbl hcl
    have hbase : EvE Gen.prog ⟨lc, m, rr⟩
        (.load .ptr (.field (.var 22) 72)) (.ptr abase.b abase.o) :=
      evLoadPtrQ lc m rr 22 bp bq blk hbl hStructM 72 abase
        (by omega) habase (hptr (by omega))
    exact evLoadI32IndexDirect lc m rr
      (.load .ptr (.field (.var 22) 72)) abase.b abase.o 4 i 23
      (GlTF.wrap32 (vals[i]'hi)) ablk hbase hcl harr.hm
      (by have := harr.hbnd i hi; omega) (t3_w32 (vals[i]'hi))
      (by simpa using harr.hval i hi)
  have hlimEv : ∀ (lc : Locals) (rr : Bool),
      Fix lc → lc 22 = some (.ptr bp bq) →
      EvE Gen.prog ⟨lc, m, rr⟩ limExpr (.int IntTy.u32 limv) := by
    intro lc rr hfix hbl
    exact evFieldU32 lc m rr 0 mp mq mblk hfix hm 80 limv
      (by omega) hLim32 hLimField
  have hcall : ∀ (lc : Locals) (rr : Bool) (vE lE : Expr) (ix : Int32),
      EvE Gen.prog ⟨lc, m, rr⟩ vE (.int IntTy.i32 (GlTF.wrap32 ix)) →
      EvE Gen.prog ⟨lc, m, rr⟩ lE (.int IntTy.u32 limv) →
      EvE Gen.prog ⟨lc, m, rr⟩ (.call 18 [vE, lE])
        (.int IntTy.i32 (if chk ix then 1 else 0)) := by
    intro lc rr vE lE ix hv hl
    exact evCallIdxOk lc m rr vE lE ix limv hLim32 hv hl
  have hFixStep : ∀ (lc : Locals) i,
      Fix lc → Fix (lc.upd 23 (.int IntTy.u32 (i + 1))) := by
    intro lc i hfix
    show (lc.upd 23 (.int IntTy.u32 (i + 1))) 0 = some (.ptr mp mq)
    rw [show (lc.upd 23 (.int IntTy.u32 (i + 1))) 0 = lc 0 from by simp [Locals.upd]]
    exact hfix
  have hloop := local_array_loop_exs (loc := loc) (m := m) (ro := ro)
    (bl := 22) (cl := 23) (by decide) (bp := bp) (bq := bq) (bblk := blk)
    (countOff := 80) (ptrOff := 72) (abase := abase) (ablk := ablk)
    (stride := 4) (foff := 0) (vals := vals)
    (valExpr := valExpr) (limExpr := limExpr) (fid := 18) (chk := chk)
    (lim := limv) (Fix := Fix) hBl hCl (by simpa [Fix] using h0) hStructM
    hptr (by omega) habase hcount (by omega) hcnt32 harr hLim32 hFixStep
    hvalAt hlimEv hcall
  obtain ⟨st', hL, hMem, hBl', hFix', hFrame', hRo'⟩ := hloop
  have hloopEq : Gen.tg3__indices_ok_loop20 =
      .loop
        (.ite (.bin .lt (some IntTy.u32) (.var 23)
          (.load (.int IntTy.u32) (.field (.var 22) 80)))
          (.ite (.un .lnot IntTy.i32 (.call 18 [valExpr, limExpr]))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          .brk)
        (incStmt 23) := by
    dsimp [valExpr, limExpr, incStmt]; rfl
  refine ⟨st', ?_, hMem, hBl', hFix', hFrame', hRo'⟩
  rw [hloopEq]
  simpa using hL


structure TextureIdxArrayAt (m : Mem) (base : Loc) (blk : Block)
    (texs : List Texture) : Prop where
  hm : m base.b = some blk
  hbnd : ∀ i (hi : i < texs.length), base.o + i * 96 + 24 ≤ blk.length
  hsource : ∀ i (hi : i < texs.length),
    List.take 4 (List.drop (base.o + i * 96 + 20) blk) =
      encodeLE 4 (GlTF.wrap32 texs[i].source)
  hsampler : ∀ i (hi : i < texs.length),
    List.take 4 (List.drop (base.o + i * 96 + 16) blk) =
      encodeLE 4 (GlTF.wrap32 texs[i].sampler)

theorem indices_loop10_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block) (texbase : Loc) (texblk : Block) (mo : Model)
    (h0 : loc 0 = some (.ptr mp mq))
    (h1 : loc 1 = some (.int IntTy.u32 0))
    (hm : m mp = some mblk) (hmblk : mq + 180 ≤ mblk.length)
    (htptr : 0 < mo.textures.length → List.take 8 (List.drop (mq + 120) mblk) =
      encodeLE 8 (ptrPack (.ptr texbase.b texbase.o)))
    (htbase : texbase.Ok)
    (htcount : List.take 4 (List.drop (mq + 128) mblk) =
      encodeLE 4 mo.textures.length)
    (ht32 : mo.textures.length < 4294967296)
    (himgcount : List.take 4 (List.drop (mq + 144) mblk) =
      encodeLE 4 mo.images.length)
    (himg32 : mo.images.length < 4294967296)
    (hsmpcount : List.take 4 (List.drop (mq + 176) mblk) =
      encodeLE 4 mo.samplers.length)
    (hsmp32 : mo.samplers.length < 4294967296)
    (htexs : TextureIdxArrayAt m texbase texblk mo.textures) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop10
      (if mo.textures.all (fun t =>
          GlTF.validOptIdx t.source mo.images.length &&
          GlTF.validOptIdx t.sampler mo.samplers.length) then Outcome.normal
       else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 0 = loc 0 := by
  let cond : Expr := .bin .lt (some IntTy.u32) (.var 1)
    (.load (.int IntTy.u32) (.field (.var 0) 128))
  let okAt : Nat → Bool := fun i =>
    match mo.textures[i]? with
    | some t => GlTF.validOptIdx t.source mo.images.length &&
        GlTF.validOptIdx t.sampler mo.samplers.length
    | none => true
  let Inv : Nat → State → Prop := fun i st =>
    st.mem = m ∧ st.locals 0 = some (.ptr mp mq) ∧
      st.locals 1 = some (.int IntTy.u32 i)
  let Keep : State → Prop := fun st =>
    st.mem = m ∧ st.locals 0 = some (.ptr mp mq)
  let body : Stmt :=
    .seq
      (.ite (.un .lnot IntTy.i32 (.call 19 [
        (.load (.int IntTy.i32)
          (.field (.index (.load .ptr (.field (.var 0) 120)) (.var 1) 96) 20)),
        (.load (.int IntTy.u32) (.field (.var 0) 144))]))
        (.ret (some (.const (.int IntTy.i32 0)))) .skip)
      (.ite (.un .lnot IntTy.i32 (.call 19 [
        (.load (.int IntTy.i32)
          (.field (.index (.load .ptr (.field (.var 0) 120)) (.var 1) 96) 16)),
        (.load (.int IntTy.u32) (.field (.var 0) 176))]))
        (.ret (some (.const (.int IntTy.i32 0)))) .skip)
  have hcond : ∀ i st, i ≤ mo.textures.length → Inv i st →
      EvE Gen.prog st cond (boolVal (decide (i < mo.textures.length))) := by
    intro i st hle hInv
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1⟩
    dsimp at hmm hlc0 hlc1
    subst mm
    have hcnt := evFieldU32 lc m rr 0 mp mq mblk hlc0 hm 128
      mo.textures.length (by omega) ht32 htcount
    exact EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 1) hlc1) hcnt
      (evalBin_lt_u32 i mo.textures.length (by omega) ht32)
  have hbody : ∀ (lc : Locals) (rr : Bool) i (hilt : i < mo.textures.length),
      lc 0 = some (.ptr mp mq) → lc 1 = some (.int IntTy.u32 i) →
      ExS Gen.prog ⟨lc, m, rr⟩ body
        (if (GlTF.validOptIdx (mo.textures[i]'hilt).source mo.images.length &&
             GlTF.validOptIdx (mo.textures[i]'hilt).sampler mo.samplers.length)
         then Outcome.normal else Outcome.ret (some (.int IntTy.i32 0)))
        ⟨lc, m, rr⟩ := by
    intro lc rr i hilt hlc0 hlc1
    let t := mo.textures[i]'hilt
    have hbase := evLoadPtrQ lc m rr 0 mp mq mblk hlc0 hm 120 texbase
      (by omega) htbase (htptr (by omega))
    have hsrcF : EvE Gen.prog ⟨lc, m, rr⟩
        (.load (.int IntTy.i32)
          (.field (.index (.load .ptr (.field (.var 0) 120)) (.var 1) 96) 20))
        (.int IntTy.i32 (GlTF.wrap32 t.source)) :=
      evLoadI32IndexField lc m rr (.load .ptr (.field (.var 0) 120))
        texbase.b texbase.o 96 20 i 1 (GlTF.wrap32 t.source) texblk hbase hlc1
        htexs.hm (by have := htexs.hbnd i hilt; omega)
        (t3_w32 t.source) (by simpa [t] using htexs.hsource i hilt)
    have hlim1 := evFieldU32 lc m rr 0 mp mq mblk hlc0 hm 144
      mo.images.length (by omega) himg32 himgcount
    have hcall1 := evCallOptIdxOk lc m rr _ _ t.source mo.images.length himg32
      hsrcF hlim1
    have hl1 := evLnotBool lc m rr _ _ (by simpa [boolVal] using hcall1)
    let ite1 : Stmt :=
      (.ite (.un .lnot IntTy.i32 (.call 19 [
        (.load (.int IntTy.i32)
          (.field (.index (.load .ptr (.field (.var 0) 120)) (.var 1) 96) 20)),
        (.load (.int IntTy.u32) (.field (.var 0) 144))]))
        (.ret (some (.const (.int IntTy.i32 0)))) .skip)
    have hsmF : EvE Gen.prog ⟨lc, m, rr⟩
        (.load (.int IntTy.i32)
          (.field (.index (.load .ptr (.field (.var 0) 120)) (.var 1) 96) 16))
        (.int IntTy.i32 (GlTF.wrap32 t.sampler)) :=
      evLoadI32IndexField lc m rr (.load .ptr (.field (.var 0) 120))
        texbase.b texbase.o 96 16 i 1 (GlTF.wrap32 t.sampler) texblk hbase hlc1
        htexs.hm (by have := htexs.hbnd i hilt; omega)
        (t3_w32 t.sampler) (by simpa [t] using htexs.hsampler i hilt)
    have hlim2 := evFieldU32 lc m rr 0 mp mq mblk hlc0 hm 176
      mo.samplers.length (by omega) hsmp32 hsmpcount
    have hcall2 := evCallOptIdxOk lc m rr _ _ t.sampler mo.samplers.length hsmp32
      hsmF hlim2
    have hl2 := evLnotBool lc m rr _ _ (by simpa [boolVal] using hcall2)
    let ite2 : Stmt :=
      (.ite (.un .lnot IntTy.i32 (.call 19 [
        (.load (.int IntTy.i32)
          (.field (.index (.load .ptr (.field (.var 0) 120)) (.var 1) 96) 16)),
        (.load (.int IntTy.u32) (.field (.var 0) 176))]))
        (.ret (some (.const (.int IntTy.i32 0)))) .skip)
    by_cases hsrc : GlTF.validOptIdx t.source mo.images.length = true
    · have ht1 : truthy (boolVal (!(GlTF.validOptIdx t.source mo.images.length))) =
          .ok false := by simp [truthy_boolVal, hsrc]
      have hs1 : ExS Gen.prog ⟨lc, m, rr⟩ ite1 Outcome.normal ⟨lc, m, rr⟩ :=
        ExS.ite (a := _) (b := .skip) (bc := false) hl1 ht1 ExS.skip
      by_cases hsam : GlTF.validOptIdx t.sampler mo.samplers.length = true
      · have ht2 : truthy (boolVal (!(GlTF.validOptIdx t.sampler mo.samplers.length))) =
            .ok false := by simp [truthy_boolVal, hsam]
        have hs2 : ExS Gen.prog ⟨lc, m, rr⟩ ite2 Outcome.normal ⟨lc, m, rr⟩ :=
          ExS.ite (a := _) (b := .skip) (bc := false) hl2 ht2 ExS.skip
        have hspec : (GlTF.validOptIdx t.source mo.images.length &&
            GlTF.validOptIdx t.sampler mo.samplers.length) = true := by
          simp [hsrc, hsam]
        have hw := ExS.seq hs1 hs2
        simpa [body, ite1, ite2, t, hsrc, hsam] using hw
      · have hsamF : GlTF.validOptIdx t.sampler mo.samplers.length = false :=
          Bool.eq_false_iff.mpr hsam
        have ht2 : truthy (boolVal (!(GlTF.validOptIdx t.sampler mo.samplers.length))) =
            .ok true := by simp [truthy_boolVal, hsamF]
        have hd2 : ExS Gen.prog ⟨lc, m, rr⟩ ite2
            (Outcome.ret (some (.int IntTy.i32 0))) ⟨lc, m, rr⟩ :=
          ExS.ite (a := _) (b := .skip) (bc := true) hl2 ht2
            (ExS.ret (EvE.const (v := .int IntTy.i32 0)))
        have hspec : (GlTF.validOptIdx t.source mo.images.length &&
            GlTF.validOptIdx t.sampler mo.samplers.length) = false := by
          simp [hsrc, hsamF]
        have hw := ExS.seq hs1 hd2
        simpa [body, ite1, ite2, t, hsrc, hsamF] using hw
    · have hsrcF : GlTF.validOptIdx t.source mo.images.length = false :=
        Bool.eq_false_iff.mpr hsrc
      have ht1 : truthy (boolVal (!(GlTF.validOptIdx t.source mo.images.length))) =
          .ok true := by simp [truthy_boolVal, hsrcF]
      have hd1 : ExS Gen.prog ⟨lc, m, rr⟩ ite1
          (Outcome.ret (some (.int IntTy.i32 0))) ⟨lc, m, rr⟩ :=
        ExS.ite (a := _) (b := .skip) (bc := true) hl1 ht1
          (ExS.ret (EvE.const (v := .int IntTy.i32 0)))
      have hspec : (GlTF.validOptIdx t.source mo.images.length &&
          GlTF.validOptIdx t.sampler mo.samplers.length) = false := by
        simp [hsrcF]
      have hw := ExS.seq_ret (a := ite1) (b := ite2) (s1 := ⟨lc, m, rr⟩)
        (v := some (.int IntTy.i32 0)) hd1
      simpa [body, ite1, ite2, t, hsrcF] using hw
  have hok : ∀ i st, i < mo.textures.length → Inv i st → okAt i = true →
      ∃ stB stS, ExS Gen.prog st body Outcome.normal stB ∧
        ExS Gen.prog stB (incStmt 1) Outcome.normal stS ∧ Inv (i + 1) stS := by
    intro i st hilt hInv hOk
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1⟩
    dsimp at hmm hlc0 hlc1
    subst mm
    let t := mo.textures[i]'hilt
    have hokV : (GlTF.validOptIdx t.source mo.images.length &&
        GlTF.validOptIdx t.sampler mo.samplers.length) = true := by
      simpa [okAt, List.getElem?_eq_getElem hilt, t] using hOk
    have hb := hbody lc rr i hilt hlc0 hlc1
    have hokP : GlTF.validOptIdx t.source mo.images.length = true ∧
        GlTF.validOptIdx t.sampler mo.samplers.length = true := by
      simpa [Bool.and_eq_true] using hokV
    have hbN : ExS Gen.prog ⟨lc, m, rr⟩ body Outcome.normal ⟨lc, m, rr⟩ := by
      simpa [t, hokP] using hb
    have hstep := incStep_exs 1 lc m rr i (by omega) (by omega) hlc1
    refine ⟨⟨lc, m, rr⟩, ⟨lc.upd 1 (.int IntTy.u32 (i + 1)), m, rr⟩,
      hbN, hstep, ?_⟩
    refine ⟨rfl, ?_, ?_⟩
    · show (lc.upd 1 (.int IntTy.u32 (i + 1))) 0 = some (.ptr mp mq)
      rw [show (lc.upd 1 (.int IntTy.u32 (i + 1))) 0 = lc 0 from by simp [Locals.upd]]
      exact hlc0
    · simp [Locals.upd]
  have hfail : ∀ i st, i < mo.textures.length → Inv i st → okAt i = false →
      ∃ stF, ExS Gen.prog st body
        (Outcome.ret (some (.int IntTy.i32 0))) stF ∧ Keep stF := by
    intro i st hilt hInv hOkF
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1⟩
    dsimp at hmm hlc0 hlc1
    subst mm
    let t := mo.textures[i]'hilt
    have hokF : (GlTF.validOptIdx t.source mo.images.length &&
        GlTF.validOptIdx t.sampler mo.samplers.length) = false := by
      simpa [okAt, List.getElem?_eq_getElem hilt, t] using hOkF
    have hb := hbody lc rr i hilt hlc0 hlc1
    have hokFP : ¬ (GlTF.validOptIdx t.source mo.images.length = true ∧
        GlTF.validOptIdx t.sampler mo.samplers.length = true) := by
      intro hp; have htrue : (GlTF.validOptIdx t.source mo.images.length &&
        GlTF.validOptIdx t.sampler mo.samplers.length) = true := by
        simpa [Bool.and_eq_true] using hp
      rw [htrue] at hokF; cases hokF
    have hbR : ExS Gen.prog ⟨lc, m, rr⟩ body
        (Outcome.ret (some (.int IntTy.i32 0))) ⟨lc, m, rr⟩ := by
      simpa [t, hokFP] using hb
    exact ⟨⟨lc, m, rr⟩, hbR, rfl, hlc0⟩
  have hkeep : ∀ i st, Inv i st → Keep st := by
    intro i st hInv; exact ⟨hInv.1, hInv.2.1⟩
  have hloop := loop_exs_gen Gen.prog mo.textures.length cond body (incStmt 1)
    okAt Inv Keep hcond hok hfail hkeep 0 ⟨loc, m, ro⟩ (by omega)
    ⟨rfl, h0, h1⟩
  obtain ⟨st', hL, hKeep⟩ := hloop
  have hrange : okRange okAt mo.textures.length 0 =
      mo.textures.all (fun t =>
        GlTF.validOptIdx t.source mo.images.length &&
        GlTF.validOptIdx t.sampler mo.samplers.length) := by
    apply okRange_all
    intro i hi
    simp [okAt, List.getElem?_eq_getElem hi]
  have hloopEq : Gen.tg3__indices_ok_loop10 =
      .loop (.ite cond body .brk) (incStmt 1) := by
    dsimp [cond, body, incStmt]; rfl
  refine ⟨st', ?_, hKeep.1, hKeep.2.trans h0.symm⟩
  rw [hloopEq]
  simpa [hrange] using hL


structure SkinIdxArrayAt (m : Mem) (base : Loc) (blk : Block)
    (skins : List Skin) (jbase : Nat → Loc) (jblk : Nat → Block) : Prop where
  hm : m base.b = some blk
  hbnd : ∀ i (hi : i < skins.length), base.o + i * 112 + 36 ≤ blk.length
  hibm : ∀ i (hi : i < skins.length),
    List.take 4 (List.drop (base.o + i * 112 + 16) blk) =
      encodeLE 4 (GlTF.wrap32 skins[i].inverseBindMatrices)
  hskel : ∀ i (hi : i < skins.length),
    List.take 4 (List.drop (base.o + i * 112 + 20) blk) =
      encodeLE 4 (GlTF.wrap32 skins[i].skeleton)
  hjptr : ∀ i (hi : i < skins.length),
    0 < skins[i].joints.length → List.take 8 (List.drop (base.o + i * 112 + 24) blk) =
      encodeLE 8 (ptrPack (.ptr (jbase i).b (jbase i).o))
  hjbase : ∀ i (hi : i < skins.length), (jbase i).Ok
  hjcount : ∀ i (hi : i < skins.length),
    List.take 4 (List.drop (base.o + i * 112 + 32) blk) =
      encodeLE 4 skins[i].joints.length
  hjlen32 : ∀ i (hi : i < skins.length), skins[i].joints.length < 4294967296
  hjarr : ∀ i (hi : i < skins.length),
    I32FieldArrayAt m (jbase i) (jblk i) 4 0 skins[i].joints


theorem indices_loop13_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block) (skbase : Loc) (skblk : Block)
    (jbase : Nat → Loc) (jblk : Nat → Block) (mo : Model)
    (nAcc nNodes : Nat)
    (h0 : loc 0 = some (.ptr mp mq))
    (h1 : loc 1 = some (.int IntTy.u32 0))
    (h3 : loc 3 = some (.int IntTy.u32 nAcc))
    (h5 : loc 5 = some (.int IntTy.u32 nNodes))
    (hm : m mp = some mblk) (hmblk : mq + 164 ≤ mblk.length)
    (hskptr : 0 < mo.skins.length → List.take 8 (List.drop (mq + 152) mblk) =
      encodeLE 8 (ptrPack (.ptr skbase.b skbase.o)))
    (hskbase : skbase.Ok)
    (hskcount : List.take 4 (List.drop (mq + 160) mblk) =
      encodeLE 4 mo.skins.length)
    (hsk32 : mo.skins.length < 4294967296)
    (hnacc32 : nAcc < 4294967296)
    (hnnodes32 : nNodes < 4294967296)
    (hskins : SkinIdxArrayAt m skbase skblk mo.skins jbase jblk) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop13
      (if mo.skins.all (fun s =>
          GlTF.validOptIdx s.inverseBindMatrices nAcc &&
          GlTF.validOptIdx s.skeleton nNodes &&
          s.joints.all (fun j => GlTF.validIdx j nNodes)) then Outcome.normal
       else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 0 = loc 0 := by
  let cond : Expr := .bin .lt (some IntTy.u32) (.var 1)
    (.load (.int IntTy.u32) (.field (.var 0) 160))
  let okAt : Nat → Bool := fun i =>
    match mo.skins[i]? with
    | some s => GlTF.validOptIdx s.inverseBindMatrices nAcc &&
        GlTF.validOptIdx s.skeleton nNodes &&
        s.joints.all (fun j => GlTF.validIdx j nNodes)
    | none => true
  let Inv : Nat → State → Prop := fun i st =>
    st.mem = m ∧ st.locals 0 = some (.ptr mp mq) ∧
      st.locals 1 = some (.int IntTy.u32 i) ∧
      st.locals 3 = some (.int IntTy.u32 nAcc) ∧
      st.locals 5 = some (.int IntTy.u32 nNodes)
  let Keep : State → Prop := fun st =>
    st.mem = m ∧ st.locals 0 = some (.ptr mp mq)
  let set16 : Stmt := .set 16 (.index (.load .ptr (.field (.var 0) 152)) (.var 1) 112)
  let ite1 : Stmt :=
    .ite (.un .lnot IntTy.i32 (.call 19 [
      (.load (.int IntTy.i32) (.field (.var 16) 16)), (.var 3)]))
      (.ret (some (.const (.int IntTy.i32 0)))) .skip
  let ite2 : Stmt :=
    .ite (.un .lnot IntTy.i32 (.call 19 [
      (.load (.int IntTy.i32) (.field (.var 16) 20)), (.var 5)]))
      (.ret (some (.const (.int IntTy.i32 0)))) .skip
  let set17 : Stmt := .set 17 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))
  let loopPart : Stmt := .seq set17 Gen.tg3__indices_ok_loop12
  let rest2 : Stmt := .seq ite2 loopPart
  let rest1 : Stmt := .seq ite1 rest2
  let body : Stmt := .seq set16 rest1
  have hcond : ∀ i st, i ≤ mo.skins.length → Inv i st →
      EvE Gen.prog st cond (boolVal (decide (i < mo.skins.length))) := by
    intro i st hle hInv
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1, hlc3, hlc5⟩
    dsimp at hmm hlc0 hlc1 hlc3 hlc5
    subst mm
    have hcnt := evFieldU32 lc m rr 0 mp mq mblk hlc0 hm 160
      mo.skins.length (by omega) hsk32 hskcount
    exact EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 1) hlc1) hcnt
      (evalBin_lt_u32 i mo.skins.length (by omega) hsk32)
  have hbodyAny : ∀ i lc rr (hilt : i < mo.skins.length),
      lc 0 = some (.ptr mp mq) → lc 1 = some (.int IntTy.u32 i) →
      lc 3 = some (.int IntTy.u32 nAcc) → lc 5 = some (.int IntTy.u32 nNodes) →
      ∃ stB, ExS Gen.prog ⟨lc, m, rr⟩ body
        (if okAt i then Outcome.normal
         else Outcome.ret (some (.int IntTy.i32 0))) stB ∧
        stB.mem = m ∧ stB.ro = rr ∧ stB.locals 0 = lc 0 ∧
        stB.locals 1 = lc 1 ∧ stB.locals 3 = lc 3 ∧ stB.locals 5 = lc 5 := by
    intro i lc rr hilt hlc0 hlc1 hlc3 hlc5
    let sk := mo.skins[i]'hilt
    have hbase := evLoadPtrQ lc m rr 0 mp mq mblk hlc0 hm 152 skbase
      (by omega) hskbase (hskptr (by omega))
    have hidx : EvE Gen.prog ⟨lc, m, rr⟩
        (.index (.load .ptr (.field (.var 0) 152)) (.var 1) 112)
        (.ptr skbase.b (skbase.o + i * 112)) := by
      simpa using evIndexPtrVar lc m rr 1 skbase.b skbase.o i skblk
        (.load .ptr (.field (.var 0) 152)) 112 hbase hlc1
        (by have := hskins.hbnd i hilt; omega) hskins.hm
    have hset16 : ExS Gen.prog ⟨lc, m, rr⟩ set16 Outcome.normal
        ⟨lc.upd 16 (.ptr skbase.b (skbase.o + i * 112)), m, rr⟩ :=
      ExS.set (i := 16) (v := .ptr skbase.b (skbase.o + i * 112)) hidx
    let lcA := lc.upd 16 (.ptr skbase.b (skbase.o + i * 112))
    have hA16 : lcA 16 = some (.ptr skbase.b (skbase.o + i * 112)) := by simp [lcA, Locals.upd]
    have hA0 : lcA 0 = lc 0 := by simp [lcA, Locals.upd]
    have hA1 : lcA 1 = lc 1 := by simp [lcA, Locals.upd]
    have hA3 : lcA 3 = lc 3 := by simp [lcA, Locals.upd]
    have hA5 : lcA 5 = lc 5 := by simp [lcA, Locals.upd]
    have hf1 := evFieldI32 lcA m rr 16 skbase.b (skbase.o + i * 112) skblk hA16 hskins.hm 16
      (GlTF.wrap32 sk.inverseBindMatrices) (by have := hskins.hbnd i hilt; omega)
      (t3_w32 sk.inverseBindMatrices) (by simpa [sk] using hskins.hibm i hilt)
    have hlim3 : EvE Gen.prog ⟨lcA, m, rr⟩ (.var 3) (.int IntTy.u32 nAcc) :=
      EvE.var (p := Gen.prog) (s := ⟨lcA, m, rr⟩) (i := 3)
        (by show lcA 3 = _; rw [hA3]; exact hlc3)
    have hc1 := evCallOptIdxOk lcA m rr _ _ sk.inverseBindMatrices nAcc hnacc32 hf1 hlim3
    have hl1 := evLnotBool lcA m rr _ _ (by simpa [boolVal] using hc1)
    have hf2 := evFieldI32 lcA m rr 16 skbase.b (skbase.o + i * 112) skblk hA16 hskins.hm 20
      (GlTF.wrap32 sk.skeleton) (by have := hskins.hbnd i hilt; omega)
      (t3_w32 sk.skeleton) (by simpa [sk] using hskins.hskel i hilt)
    have hlim5 : EvE Gen.prog ⟨lcA, m, rr⟩ (.var 5) (.int IntTy.u32 nNodes) :=
      EvE.var (p := Gen.prog) (s := ⟨lcA, m, rr⟩) (i := 5)
        (by show lcA 5 = _; rw [hA5]; exact hlc5)
    have hc2 := evCallOptIdxOk lcA m rr _ _ sk.skeleton nNodes hnnodes32 hf2 hlim5
    have hl2 := evLnotBool lcA m rr _ _ (by simpa [boolVal] using hc2)
    by_cases hfirst : GlTF.validOptIdx sk.inverseBindMatrices nAcc = true
    · have hskip1 : ExS Gen.prog ⟨lcA, m, rr⟩ ite1 Outcome.normal ⟨lcA, m, rr⟩ :=
        ExS.ite (a := _) (b := .skip) (bc := false) hl1 (by
          have hF : (!(GlTF.validOptIdx sk.inverseBindMatrices nAcc)) = false := by
            simp [hfirst]
          simp [truthy_boolVal, hF]) ExS.skip
      by_cases hsecond : GlTF.validOptIdx sk.skeleton nNodes = true
      · have hskip2 : ExS Gen.prog ⟨lcA, m, rr⟩ ite2 Outcome.normal ⟨lcA, m, rr⟩ :=
          ExS.ite (a := _) (b := .skip) (bc := false) hl2 (by
            have hF : (!(GlTF.validOptIdx sk.skeleton nNodes)) = false := by
              simp [hsecond]
            simp [truthy_boolVal, hF]) ExS.skip
        have hset17 : ExS Gen.prog ⟨lcA, m, rr⟩ set17 Outcome.normal
            ⟨lcA.upd 17 (.int IntTy.u32 0), m, rr⟩ :=
          ExS.set (i := 17)
            (EvE.cast (EvE.const (v := .int IntTy.i32 0)) evalCast_u32_i32_zero)
        let lcB := lcA.upd 17 (.int IntTy.u32 0)
        have hB16 : lcB 16 = some (.ptr skbase.b (skbase.o + i * 112)) := by
          rw [show lcB 16 = lcA 16 from by simp [lcB, Locals.upd]]; exact hA16
        have hB17 : lcB 17 = some (.int IntTy.u32 0) := by simp [lcB, Locals.upd]
        have hB5 : lcB 5 = some (.int IntTy.u32 nNodes) := by
          rw [show lcB 5 = lcA 5 from by simp [lcB, Locals.upd]]
          rw [hA5]; exact hlc5
        obtain ⟨stI, hInner, hMemI, h16I, h5I, hFrameI, hRoI⟩ :=
          indices_loop12_exs (loc := lcB) (m := m) (ro := rr)
            (bp := skbase.b) (bq := skbase.o + i * 112) (blk := skblk)
            (abase := jbase i) (ablk := jblk i) (vals := sk.joints) (limv := nNodes)
            hB16 hB17 hB5 hskins.hm
            (by have := hskins.hbnd i hilt; omega)
            (by have := hskins.hbnd i hilt; omega)
            (by simpa [sk] using hskins.hjptr i hilt)
            (hskins.hjbase i hilt)
            (by simpa [sk] using hskins.hjcount i hilt)
            (by simpa [sk] using hskins.hjlen32 i hilt)
            hnnodes32 (by simpa [sk] using hskins.hjarr i hilt)
        have h0I : stI.locals 0 = lc 0 := by
          rw [hFrameI 0 (by decide)]; show lcB 0 = lc 0; simp [lcB, lcA, Locals.upd]
        have h1I : stI.locals 1 = lc 1 := by
          rw [hFrameI 1 (by decide)]; show lcB 1 = lc 1; simp [lcB, lcA, Locals.upd]
        have h3I : stI.locals 3 = lc 3 := by
          rw [hFrameI 3 (by decide)]; show lcB 3 = lc 3; simp [lcB, lcA, Locals.upd]
        have h5I' : stI.locals 5 = lc 5 := by
          rw [hFrameI 5 (by decide)]; show lcB 5 = lc 5; simp [lcB, lcA, Locals.upd]
        by_cases hjall : sk.joints.all (fun j => GlTF.validIdx j nNodes) = true
        · have hInnerN : ExS Gen.prog ⟨lcB, m, rr⟩ Gen.tg3__indices_ok_loop12
              Outcome.normal stI := by simpa [hjall] using hInner
          have hsetLoop : ExS Gen.prog ⟨lcA, m, rr⟩ loopPart Outcome.normal stI :=
            ExS.seq hset17 hInnerN
          have hRest2 : ExS Gen.prog ⟨lcA, m, rr⟩ rest2 Outcome.normal stI :=
            ExS.seq hskip2 hsetLoop
          have hRest1 : ExS Gen.prog ⟨lcA, m, rr⟩ rest1 Outcome.normal stI :=
            ExS.seq hskip1 hRest2
          have hwhole : ExS Gen.prog ⟨lc, m, rr⟩ body Outcome.normal stI :=
            ExS.seq hset16 hRest1
          have hokT : okAt i = true := by
            simp [okAt, List.getElem?_eq_getElem hilt, sk, hfirst, hsecond, hjall]
          exact ⟨stI, by simpa [hokT] using hwhole, hMemI, hRoI,
            h0I, h1I, h3I, h5I'⟩
        · have hjF : sk.joints.all (fun j => GlTF.validIdx j nNodes) = false :=
            Bool.eq_false_iff.mpr hjall
          have hInnerR : ExS Gen.prog ⟨lcB, m, rr⟩ Gen.tg3__indices_ok_loop12
              (Outcome.ret (some (.int IntTy.i32 0))) stI := by
            simpa [hjF] using hInner
          have hsetLoop : ExS Gen.prog ⟨lcA, m, rr⟩ loopPart
              (Outcome.ret (some (.int IntTy.i32 0))) stI :=
            ExS.seq hset17 hInnerR
          have hRest2 : ExS Gen.prog ⟨lcA, m, rr⟩ rest2
              (Outcome.ret (some (.int IntTy.i32 0))) stI :=
            ExS.seq hskip2 hsetLoop
          have hRest1 : ExS Gen.prog ⟨lcA, m, rr⟩ rest1
              (Outcome.ret (some (.int IntTy.i32 0))) stI :=
            ExS.seq hskip1 hRest2
          have hwhole : ExS Gen.prog ⟨lc, m, rr⟩ body
              (Outcome.ret (some (.int IntTy.i32 0))) stI :=
            ExS.seq hset16 hRest1
          have hokF : okAt i = false := by
            simp [okAt, List.getElem?_eq_getElem hilt, sk, hfirst, hsecond, hjF]
          exact ⟨stI, by simpa [hokF] using hwhole, hMemI, hRoI,
            h0I, h1I, h3I, h5I'⟩
      · have hsecondF : GlTF.validOptIdx sk.skeleton nNodes = false :=
          Bool.eq_false_iff.mpr hsecond
        have hd2 : ExS Gen.prog ⟨lcA, m, rr⟩ ite2
            (Outcome.ret (some (.int IntTy.i32 0))) ⟨lcA, m, rr⟩ :=
          ExS.ite (a := _) (b := .skip) (bc := true) hl2 (by
            have hF : (!(GlTF.validOptIdx sk.skeleton nNodes)) = true := by
              simp [hsecondF]
            simp [truthy_boolVal, hF]) (ExS.ret (EvE.const (v := .int IntTy.i32 0)))
        have hRest2 : ExS Gen.prog ⟨lcA, m, rr⟩ rest2
            (Outcome.ret (some (.int IntTy.i32 0))) ⟨lcA, m, rr⟩ :=
          ExS.seq_ret (a := ite2) (b := loopPart) (s1 := ⟨lcA, m, rr⟩)
            (v := some (.int IntTy.i32 0)) hd2
        have hRest1 : ExS Gen.prog ⟨lcA, m, rr⟩ rest1
            (Outcome.ret (some (.int IntTy.i32 0))) ⟨lcA, m, rr⟩ :=
          ExS.seq hskip1 hRest2
        have hwhole : ExS Gen.prog ⟨lc, m, rr⟩ body
            (Outcome.ret (some (.int IntTy.i32 0))) ⟨lcA, m, rr⟩ :=
          ExS.seq hset16 hRest1
        have hokF : okAt i = false := by
          simp [okAt, List.getElem?_eq_getElem hilt, sk, hfirst, hsecondF]
        exact ⟨⟨lcA, m, rr⟩, by simpa [hokF] using hwhole, rfl, rfl,
          hA0, hA1, hA3, hA5⟩
    · have hfirstF : GlTF.validOptIdx sk.inverseBindMatrices nAcc = false :=
        Bool.eq_false_iff.mpr hfirst
      have hd1 : ExS Gen.prog ⟨lcA, m, rr⟩ ite1
          (Outcome.ret (some (.int IntTy.i32 0))) ⟨lcA, m, rr⟩ :=
        ExS.ite (a := _) (b := .skip) (bc := true) hl1 (by
          have hF : (!(GlTF.validOptIdx sk.inverseBindMatrices nAcc)) = true := by
            simp [hfirstF]
          simp [truthy_boolVal, hF]) (ExS.ret (EvE.const (v := .int IntTy.i32 0)))
      have hRest1 : ExS Gen.prog ⟨lcA, m, rr⟩ rest1
          (Outcome.ret (some (.int IntTy.i32 0))) ⟨lcA, m, rr⟩ :=
        ExS.seq_ret (a := ite1) (b := rest2) (s1 := ⟨lcA, m, rr⟩)
          (v := some (.int IntTy.i32 0)) hd1
      have hwhole : ExS Gen.prog ⟨lc, m, rr⟩ body
          (Outcome.ret (some (.int IntTy.i32 0))) ⟨lcA, m, rr⟩ :=
        ExS.seq hset16 hRest1
      have hokF : okAt i = false := by
        simp [okAt, List.getElem?_eq_getElem hilt, sk, hfirstF]
      exact ⟨⟨lcA, m, rr⟩, by simpa [hokF] using hwhole, rfl, rfl,
        hA0, hA1, hA3, hA5⟩
  have hok : ∀ i st, i < mo.skins.length → Inv i st → okAt i = true →
      ∃ stB stS, ExS Gen.prog st body Outcome.normal stB ∧
        ExS Gen.prog stB (incStmt 1) Outcome.normal stS ∧ Inv (i + 1) stS := by
    intro i st hilt hInv hOk
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1, hlc3, hlc5⟩
    dsimp at hmm hlc0 hlc1 hlc3 hlc5
    subst mm
    obtain ⟨stB, hb, hMemB, hRoB, h0B, h1B, h3B, h5B⟩ :=
      hbodyAny i lc rr hilt hlc0 hlc1 hlc3 hlc5
    have hbN : ExS Gen.prog ⟨lc, m, rr⟩ body Outcome.normal stB := by
      simpa [hOk] using hb
    cases stB with
    | mk lcB mmB rrB =>
      dsimp at hMemB hRoB h0B h1B h3B h5B
      subst mmB
      subst rrB
      have h1Bv : lcB 1 = some (.int IntTy.u32 i) := by rw [h1B]; exact hlc1
      have hstep := incStep_exs 1 lcB m rr i (by omega) (by omega) h1Bv
      refine ⟨⟨lcB, m, rr⟩, ⟨lcB.upd 1 (.int IntTy.u32 (i + 1)), m, rr⟩,
        hbN, hstep, ?_⟩
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 0 = some (.ptr mp mq)
        rw [show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 0 = lcB 0 from by simp [Locals.upd]]
        rw [h0B]; exact hlc0
      · simp [Locals.upd]
      · show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 3 = some (.int IntTy.u32 nAcc)
        rw [show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 3 = lcB 3 from by simp [Locals.upd]]
        rw [h3B]; exact hlc3
      · show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 5 = some (.int IntTy.u32 nNodes)
        rw [show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 5 = lcB 5 from by simp [Locals.upd]]
        rw [h5B]; exact hlc5
  have hfail : ∀ i st, i < mo.skins.length → Inv i st → okAt i = false →
      ∃ stF, ExS Gen.prog st body
        (Outcome.ret (some (.int IntTy.i32 0))) stF ∧ Keep stF := by
    intro i st hilt hInv hOkF
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1, hlc3, hlc5⟩
    dsimp at hmm hlc0 hlc1 hlc3 hlc5
    subst mm
    obtain ⟨stB, hb, hMemB, hRoB, h0B, h1B, h3B, h5B⟩ :=
      hbodyAny i lc rr hilt hlc0 hlc1 hlc3 hlc5
    have hbR : ExS Gen.prog ⟨lc, m, rr⟩ body
        (Outcome.ret (some (.int IntTy.i32 0))) stB := by
      simpa [hOkF] using hb
    exact ⟨stB, hbR, hMemB, by rw [h0B]; exact hlc0⟩
  have hkeep : ∀ i st, Inv i st → Keep st := by
    intro i st hInv; exact ⟨hInv.1, hInv.2.1⟩
  have hloop := loop_exs_gen Gen.prog mo.skins.length cond body (incStmt 1)
    okAt Inv Keep hcond hok hfail hkeep 0 ⟨loc, m, ro⟩ (by omega)
    ⟨rfl, h0, h1, h3, h5⟩
  obtain ⟨st', hL, hKeep⟩ := hloop
  have hrange : okRange okAt mo.skins.length 0 =
      mo.skins.all (fun s =>
        GlTF.validOptIdx s.inverseBindMatrices nAcc &&
        GlTF.validOptIdx s.skeleton nNodes &&
        s.joints.all (fun j => GlTF.validIdx j nNodes)) := by
    apply okRange_all
    intro i hi
    simp [okAt, List.getElem?_eq_getElem hi]
  have hloopEq : Gen.tg3__indices_ok_loop13 =
      .loop (.ite cond body .brk) (incStmt 1) := by
    dsimp [cond, body, set16, rest1, rest2, ite1, ite2, loopPart, set17, incStmt]; rfl
  refine ⟨st', ?_, hKeep.1, hKeep.2.trans h0.symm⟩
  rw [hloopEq]
  simpa [hrange] using hL


structure MaterialIdxArrayAt (m : Mem) (base : Loc) (blk : Block)
    (mats : List Material)
    (lbase : Nat → Loc) (lblk : Nat → Block) : Prop where
  hm : m base.b = some blk
  hbnd : ∀ i (hi : i < mats.length), base.o + i * 696 + 548 ≤ blk.length
  hbaseColor : ∀ i (hi : i < mats.length),
    List.take 4 (List.drop (base.o + i * 696 + 120) blk) =
      encodeLE 4 (GlTF.wrap32 mats[i].pbr.baseColorTexture.index)
  hmetal : ∀ i (hi : i < mats.length),
    List.take 4 (List.drop (base.o + i * 696 + 216) blk) =
      encodeLE 4 (GlTF.wrap32 mats[i].pbr.metallicRoughnessTexture.index)
  hnormal : ∀ i (hi : i < mats.length),
    List.take 4 (List.drop (base.o + i * 696 + 368) blk) =
      encodeLE 4 (GlTF.wrap32 mats[i].normalTexture.index)
  hoccl : ∀ i (hi : i < mats.length),
    List.take 4 (List.drop (base.o + i * 696 + 456) blk) =
      encodeLE 4 (GlTF.wrap32 mats[i].occlusionTexture.index)
  hemis : ∀ i (hi : i < mats.length),
    List.take 4 (List.drop (base.o + i * 696 + 544) blk) =
      encodeLE 4 (GlTF.wrap32 mats[i].emissiveTexture.index)
  hlptr : ∀ i (hi : i < mats.length),
    0 < mats[i].lods.length → List.take 8 (List.drop (base.o + i * 696 + 72) blk) =
      encodeLE 8 (ptrPack (.ptr (lbase i).b (lbase i).o))
  hlbase : ∀ i (hi : i < mats.length), (lbase i).Ok
  hlcount : ∀ i (hi : i < mats.length),
    List.take 4 (List.drop (base.o + i * 696 + 80) blk) =
      encodeLE 4 mats[i].lods.length
  hllen32 : ∀ i (hi : i < mats.length), mats[i].lods.length < 4294967296
  hlarr : ∀ i (hi : i < mats.length),
    I32FieldArrayAt m (lbase i) (lblk i) 4 0 mats[i].lods


structure SceneIdxArrayAt (m : Mem) (base : Loc) (blk : Block)
    (scenes : List Scene)
    (nbase : Nat → Loc) (nblk : Nat → Block)
    (ebase : Nat → Loc) (eblk : Nat → Block) : Prop where
  hm : m base.b = some blk
  hbnd : ∀ i (hi : i < scenes.length), base.o + i * 120 + 44 ≤ blk.length
  hnptr : ∀ i (hi : i < scenes.length),
    0 < scenes[i].nodes.length → List.take 8 (List.drop (base.o + i * 120 + 16) blk) =
      encodeLE 8 (ptrPack (.ptr (nbase i).b (nbase i).o))
  hnbase : ∀ i (hi : i < scenes.length), (nbase i).Ok
  hncount : ∀ i (hi : i < scenes.length),
    List.take 4 (List.drop (base.o + i * 120 + 24) blk) =
      encodeLE 4 scenes[i].nodes.length
  hnlen32 : ∀ i (hi : i < scenes.length), scenes[i].nodes.length < 4294967296
  hnarr : ∀ i (hi : i < scenes.length),
    I32FieldArrayAt m (nbase i) (nblk i) 4 0 scenes[i].nodes
  heptr : ∀ i (hi : i < scenes.length),
    0 < scenes[i].audioEmitters.length → List.take 8 (List.drop (base.o + i * 120 + 32) blk) =
      encodeLE 8 (ptrPack (.ptr (ebase i).b (ebase i).o))
  hebase : ∀ i (hi : i < scenes.length), (ebase i).Ok
  hecount : ∀ i (hi : i < scenes.length),
    List.take 4 (List.drop (base.o + i * 120 + 40) blk) =
      encodeLE 4 scenes[i].audioEmitters.length
  helen32 : ∀ i (hi : i < scenes.length),
    scenes[i].audioEmitters.length < 4294967296
  hearr : ∀ i (hi : i < scenes.length),
    I32FieldArrayAt m (ebase i) (eblk i) 4 0 scenes[i].audioEmitters

theorem indices_loop19_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block) (scbase : Loc) (scblk : Block)
    (nbase : Nat → Loc) (nblk : Nat → Block)
    (ebase : Nat → Loc) (eblk : Nat → Block) (mo : Model)
    (nNodes : Nat)
    (h0 : loc 0 = some (.ptr mp mq))
    (h1 : loc 1 = some (.int IntTy.u32 0))
    (h5 : loc 5 = some (.int IntTy.u32 nNodes))
    (hm : m mp = some mblk) (hmblk : mq + 244 ≤ mblk.length)
    (hscptr : 0 < mo.scenes.length → List.take 8 (List.drop (mq + 200) mblk) =
      encodeLE 8 (ptrPack (.ptr scbase.b scbase.o)))
    (hscbase : scbase.Ok)
    (hsccount : List.take 4 (List.drop (mq + 208) mblk) =
      encodeLE 4 mo.scenes.length)
    (hsc32 : mo.scenes.length < 4294967296)
    (hnnodes32 : nNodes < 4294967296)
    (haecount : List.take 4 (List.drop (mq + 240) mblk) =
      encodeLE 4 mo.audioEmitters.length)
    (hae32 : mo.audioEmitters.length < 4294967296)
    (hscenes : SceneIdxArrayAt m scbase scblk mo.scenes nbase nblk ebase eblk) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop19
      (if mo.scenes.all (fun sc =>
          sc.nodes.all (fun n => GlTF.validIdx n nNodes) &&
          sc.audioEmitters.all (fun e => GlTF.validIdx e mo.audioEmitters.length))
       then Outcome.normal else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 0 = loc 0 := by
  let cond : Expr := .bin .lt (some IntTy.u32) (.var 1)
    (.load (.int IntTy.u32) (.field (.var 0) 208))
  let okAt : Nat → Bool := fun i =>
    match mo.scenes[i]? with
    | some sc => sc.nodes.all (fun n => GlTF.validIdx n nNodes) &&
        sc.audioEmitters.all (fun e => GlTF.validIdx e mo.audioEmitters.length)
    | none => true
  let Inv : Nat → State → Prop := fun i st =>
    st.mem = m ∧ st.locals 0 = some (.ptr mp mq) ∧
      st.locals 1 = some (.int IntTy.u32 i) ∧
      st.locals 5 = some (.int IntTy.u32 nNodes)
  let Keep : State → Prop := fun st =>
    st.mem = m ∧ st.locals 0 = some (.ptr mp mq)
  let set20 : Stmt := .set 20 (.index (.load .ptr (.field (.var 0) 200)) (.var 1) 120)
  let set21 : Stmt := .set 21 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))
  let part1 : Stmt := .seq set21 Gen.tg3__indices_ok_loop17
  let part2 : Stmt := .seq set21 Gen.tg3__indices_ok_loop18
  let body : Stmt := .seq set20 (.seq part1 part2)
  have hcond : ∀ i st, i ≤ mo.scenes.length → Inv i st →
      EvE Gen.prog st cond (boolVal (decide (i < mo.scenes.length))) := by
    intro i st hle hInv
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1, hlc5⟩
    dsimp at hmm hlc0 hlc1 hlc5
    subst mm
    have hcnt := evFieldU32 lc m rr 0 mp mq mblk hlc0 hm 208
      mo.scenes.length (by omega) hsc32 hsccount
    exact EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 1) hlc1) hcnt
      (evalBin_lt_u32 i mo.scenes.length (by omega) hsc32)
  have hbodyAny : ∀ i lc rr (hilt : i < mo.scenes.length),
      lc 0 = some (.ptr mp mq) → lc 1 = some (.int IntTy.u32 i) →
      lc 5 = some (.int IntTy.u32 nNodes) →
      ∃ stB, ExS Gen.prog ⟨lc, m, rr⟩ body
        (if okAt i then Outcome.normal
         else Outcome.ret (some (.int IntTy.i32 0))) stB ∧
        stB.mem = m ∧ stB.ro = rr ∧ stB.locals 0 = lc 0 ∧
        stB.locals 1 = lc 1 ∧ stB.locals 5 = lc 5 := by
    intro i lc rr hilt hlc0 hlc1 hlc5
    let sc := mo.scenes[i]'hilt
    have hbase := evLoadPtrQ lc m rr 0 mp mq mblk hlc0 hm 200 scbase
      (by omega) hscbase (hscptr (by omega))
    have hidx : EvE Gen.prog ⟨lc, m, rr⟩
        (.index (.load .ptr (.field (.var 0) 200)) (.var 1) 120)
        (.ptr scbase.b (scbase.o + i * 120)) := by
      simpa using evIndexPtrVar lc m rr 1 scbase.b scbase.o i scblk
        (.load .ptr (.field (.var 0) 200)) 120 hbase hlc1
        (by have := hscenes.hbnd i hilt; omega) hscenes.hm
    have hset20 : ExS Gen.prog ⟨lc, m, rr⟩ set20 Outcome.normal
        ⟨lc.upd 20 (.ptr scbase.b (scbase.o + i * 120)), m, rr⟩ :=
      ExS.set (i := 20) (v := .ptr scbase.b (scbase.o + i * 120)) hidx
    let lcA := lc.upd 20 (.ptr scbase.b (scbase.o + i * 120))
    have hA20 : lcA 20 = some (.ptr scbase.b (scbase.o + i * 120)) := by simp [lcA, Locals.upd]
    have hset21A : ExS Gen.prog ⟨lcA, m, rr⟩ set21 Outcome.normal
        ⟨lcA.upd 21 (.int IntTy.u32 0), m, rr⟩ :=
      ExS.set (i := 21)
        (EvE.cast (EvE.const (v := .int IntTy.i32 0)) evalCast_u32_i32_zero)
    let lcB := lcA.upd 21 (.int IntTy.u32 0)
    have hB20 : lcB 20 = some (.ptr scbase.b (scbase.o + i * 120)) := by
      rw [show lcB 20 = lcA 20 from by simp [lcB, Locals.upd]]; exact hA20
    have hB21 : lcB 21 = some (.int IntTy.u32 0) := by simp [lcB, Locals.upd]
    have hB5 : lcB 5 = some (.int IntTy.u32 nNodes) := by
      rw [show lcB 5 = lcA 5 from by simp [lcB, Locals.upd]]
      show lcA 5 = _; rw [show lcA 5 = lc 5 from by simp [lcA, Locals.upd]]; exact hlc5
    obtain ⟨st1, hLoop17, hMem1, h20_1, h5_1, hFrame1, hRo1⟩ :=
      indices_loop17_exs (loc := lcB) (m := m) (ro := rr)
        (bp := scbase.b) (bq := scbase.o + i * 120) (blk := scblk)
        (abase := nbase i) (ablk := nblk i) (vals := sc.nodes) (limv := nNodes)
        hB20 hB21 hB5 hscenes.hm
        (by have := hscenes.hbnd i hilt; omega)
        (by have := hscenes.hbnd i hilt; omega)
        (by simpa [sc] using hscenes.hnptr i hilt)
        (hscenes.hnbase i hilt)
        (by simpa [sc] using hscenes.hncount i hilt)
        (by simpa [sc] using hscenes.hnlen32 i hilt)
        hnnodes32 (by simpa [sc] using hscenes.hnarr i hilt)
    have hsetPart1 : ExS Gen.prog ⟨lcA, m, rr⟩ part1
        (if sc.nodes.all (fun n => GlTF.validIdx n nNodes) then Outcome.normal
         else Outcome.ret (some (.int IntTy.i32 0))) st1 :=
      ExS.seq hset21A hLoop17
    have h0_1 : st1.locals 0 = lc 0 := by
      rw [hFrame1 0 (by decide)]; show lcB 0 = lc 0; simp [lcB, lcA, Locals.upd]
    have h1_1 : st1.locals 1 = lc 1 := by
      rw [hFrame1 1 (by decide)]; show lcB 1 = lc 1; simp [lcB, lcA, Locals.upd]
    have h5_1' : st1.locals 5 = lc 5 := by
      rw [hFrame1 5 (by decide)]; show lcB 5 = lc 5; simp [lcB, lcA, Locals.upd]
    by_cases hn : sc.nodes.all (fun n => GlTF.validIdx n nNodes) = true
    · have hPart1N : ExS Gen.prog ⟨lcA, m, rr⟩ part1 Outcome.normal st1 := by
        simpa [hn] using hsetPart1
      let lcC := st1.locals.upd 21 (.int IntTy.u32 0)
      have hset21C : ExS Gen.prog st1 set21 Outcome.normal ⟨lcC, m, rr⟩ := by
        have h := ExS.set (p := Gen.prog) (s := st1) (i := 21)
          (EvE.cast (EvE.const (v := .int IntTy.i32 0)) evalCast_u32_i32_zero)
        simpa [set21, lcC, hMem1, hRo1] using h
      have hC20 : lcC 20 = some (.ptr scbase.b (scbase.o + i * 120)) := by
        rw [show lcC 20 = st1.locals 20 from by simp [lcC, Locals.upd]]
        exact h20_1
      have hC21 : lcC 21 = some (.int IntTy.u32 0) := by simp [lcC, Locals.upd]
      have hC0 : lcC 0 = some (.ptr mp mq) := by
        rw [show lcC 0 = st1.locals 0 from by simp [lcC, Locals.upd]]
        rw [h0_1]; exact hlc0
      obtain ⟨st2, hLoop18, hMem2, h20_2, h0_2, hFrame2, hRo2⟩ :=
        indices_loop18_exs (loc := lcC) (m := m) (ro := rr)
          (mp := mp) (mq := mq) (mblk := mblk)
          (bp := scbase.b) (bq := scbase.o + i * 120) (blk := scblk)
          (abase := ebase i) (ablk := eblk i)
          (vals := sc.audioEmitters) (limv := mo.audioEmitters.length)
          hC0 hC20 hC21 hm hmblk haecount hae32 hscenes.hm
          (by have := hscenes.hbnd i hilt; omega)
          (by simpa [sc] using hscenes.heptr i hilt)
          (hscenes.hebase i hilt)
          (by simpa [sc] using hscenes.hecount i hilt)
          (by simpa [sc] using hscenes.helen32 i hilt)
          (by simpa [sc] using hscenes.hearr i hilt)
      have h0_2' : st2.locals 0 = lc 0 := by
        rw [hFrame2 0 (by decide)]
        show lcC 0 = lc 0
        rw [show lcC 0 = st1.locals 0 from by simp [lcC, Locals.upd]]
        exact h0_1
      have h1_2' : st2.locals 1 = lc 1 := by
        rw [hFrame2 1 (by decide)]
        show lcC 1 = lc 1
        rw [show lcC 1 = st1.locals 1 from by simp [lcC, Locals.upd]]
        exact h1_1
      have h5_2' : st2.locals 5 = lc 5 := by
        rw [hFrame2 5 (by decide)]
        show lcC 5 = lc 5
        rw [show lcC 5 = st1.locals 5 from by simp [lcC, Locals.upd]]
        exact h5_1'
      have hPart2 : ExS Gen.prog st1 part2
          (if sc.audioEmitters.all (fun e => GlTF.validIdx e mo.audioEmitters.length)
           then Outcome.normal else Outcome.ret (some (.int IntTy.i32 0))) st2 :=
        ExS.seq hset21C hLoop18
      by_cases he : sc.audioEmitters.all (fun e => GlTF.validIdx e mo.audioEmitters.length) = true
      · have hPart2N : ExS Gen.prog st1 part2 Outcome.normal st2 := by
          simpa [he] using hPart2
        have hRest : ExS Gen.prog ⟨lcA, m, rr⟩ (.seq part1 part2) Outcome.normal st2 :=
          ExS.seq hPart1N hPart2N
        have hwhole : ExS Gen.prog ⟨lc, m, rr⟩ body Outcome.normal st2 :=
          ExS.seq hset20 hRest
        have hokT : okAt i = true := by
          simp [okAt, List.getElem?_eq_getElem hilt, sc, hn, he]
        exact ⟨st2, by simpa [hokT] using hwhole, hMem2, hRo2, h0_2', h1_2', h5_2'⟩
      · have heF : sc.audioEmitters.all (fun e => GlTF.validIdx e mo.audioEmitters.length) = false :=
          Bool.eq_false_iff.mpr he
        have hPart2R : ExS Gen.prog st1 part2
            (Outcome.ret (some (.int IntTy.i32 0))) st2 := by
          simpa [heF] using hPart2
        have hRest : ExS Gen.prog ⟨lcA, m, rr⟩ (.seq part1 part2)
            (Outcome.ret (some (.int IntTy.i32 0))) st2 :=
          ExS.seq hPart1N hPart2R
        have hwhole : ExS Gen.prog ⟨lc, m, rr⟩ body
            (Outcome.ret (some (.int IntTy.i32 0))) st2 :=
          ExS.seq hset20 hRest
        have hokF : okAt i = false := by
          simp [okAt, List.getElem?_eq_getElem hilt, sc, hn, heF]
        exact ⟨st2, by simpa [hokF] using hwhole, hMem2, hRo2, h0_2', h1_2', h5_2'⟩
    · have hnF : sc.nodes.all (fun n => GlTF.validIdx n nNodes) = false :=
        Bool.eq_false_iff.mpr hn
      have hPart1R : ExS Gen.prog ⟨lcA, m, rr⟩ part1
          (Outcome.ret (some (.int IntTy.i32 0))) st1 := by
        simpa [hnF] using hsetPart1
      have hRest : ExS Gen.prog ⟨lcA, m, rr⟩ (.seq part1 part2)
          (Outcome.ret (some (.int IntTy.i32 0))) st1 :=
        ExS.seq_ret hPart1R
      have hwhole : ExS Gen.prog ⟨lc, m, rr⟩ body
          (Outcome.ret (some (.int IntTy.i32 0))) st1 :=
        ExS.seq hset20 hRest
      have hokF : okAt i = false := by
        simp [okAt, List.getElem?_eq_getElem hilt, sc, hnF]
      exact ⟨st1, by simpa [hokF] using hwhole, hMem1, hRo1, h0_1, h1_1, h5_1'⟩
  have hok : ∀ i st, i < mo.scenes.length → Inv i st → okAt i = true →
      ∃ stB stS, ExS Gen.prog st body Outcome.normal stB ∧
        ExS Gen.prog stB (incStmt 1) Outcome.normal stS ∧ Inv (i + 1) stS := by
    intro i st hilt hInv hOk
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1, hlc5⟩
    dsimp at hmm hlc0 hlc1 hlc5
    subst mm
    obtain ⟨stB, hb, hMemB, hRoB, h0B, h1B, h5B⟩ :=
      hbodyAny i lc rr hilt hlc0 hlc1 hlc5
    have hbN : ExS Gen.prog ⟨lc, m, rr⟩ body Outcome.normal stB := by
      simpa [hOk] using hb
    cases stB with
    | mk lcB mmB rrB =>
      dsimp at hMemB hRoB h0B h1B h5B
      subst mmB
      subst rrB
      have h1Bv : lcB 1 = some (.int IntTy.u32 i) := by rw [h1B]; exact hlc1
      have hstep := incStep_exs 1 lcB m rr i (by omega) (by omega) h1Bv
      refine ⟨⟨lcB, m, rr⟩, ⟨lcB.upd 1 (.int IntTy.u32 (i + 1)), m, rr⟩,
        hbN, hstep, ?_⟩
      refine ⟨rfl, ?_, ?_, ?_⟩
      · show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 0 = some (.ptr mp mq)
        rw [show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 0 = lcB 0 from by simp [Locals.upd]]
        rw [h0B]; exact hlc0
      · simp [Locals.upd]
      · show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 5 = some (.int IntTy.u32 nNodes)
        rw [show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 5 = lcB 5 from by simp [Locals.upd]]
        rw [h5B]; exact hlc5
  have hfail : ∀ i st, i < mo.scenes.length → Inv i st → okAt i = false →
      ∃ stF, ExS Gen.prog st body
        (Outcome.ret (some (.int IntTy.i32 0))) stF ∧ Keep stF := by
    intro i st hilt hInv hOkF
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1, hlc5⟩
    dsimp at hmm hlc0 hlc1 hlc5
    subst mm
    obtain ⟨stB, hb, hMemB, hRoB, h0B, h1B, h5B⟩ :=
      hbodyAny i lc rr hilt hlc0 hlc1 hlc5
    have hbR : ExS Gen.prog ⟨lc, m, rr⟩ body
        (Outcome.ret (some (.int IntTy.i32 0))) stB := by
      simpa [hOkF] using hb
    exact ⟨stB, hbR, hMemB, by rw [h0B]; exact hlc0⟩
  have hkeep : ∀ i st, Inv i st → Keep st := by
    intro i st hInv; exact ⟨hInv.1, hInv.2.1⟩
  have hloop := loop_exs_gen Gen.prog mo.scenes.length cond body (incStmt 1)
    okAt Inv Keep hcond hok hfail hkeep 0 ⟨loc, m, ro⟩ (by omega)
    ⟨rfl, h0, h1, h5⟩
  obtain ⟨st', hL, hKeep⟩ := hloop
  have hrange : okRange okAt mo.scenes.length 0 =
      mo.scenes.all (fun sc =>
        sc.nodes.all (fun n => GlTF.validIdx n nNodes) &&
        sc.audioEmitters.all (fun e => GlTF.validIdx e mo.audioEmitters.length)) := by
    apply okRange_all
    intro i hi
    simp [okAt, List.getElem?_eq_getElem hi]
  have hloopEq : Gen.tg3__indices_ok_loop19 =
      .loop (.ite cond body .brk) (incStmt 1) := by
    dsimp [cond, body, set20, part1, part2, set21, incStmt]; rfl
  refine ⟨st', ?_, hKeep.1, hKeep.2.trans h0.symm⟩
  rw [hloopEq]
  simpa [hrange] using hL


theorem optCheckSkip (loc : Locals) (m : Mem) (ro : Bool)
    (fe le : Expr) (ix : Int32) (lim : Nat) (h32 : lim < 4294967296)
    (hf : EvE Gen.prog ⟨loc, m, ro⟩ fe (.int IntTy.i32 (GlTF.wrap32 ix)))
    (hl : EvE Gen.prog ⟨loc, m, ro⟩ le (.int IntTy.u32 lim))
    (hok : GlTF.validOptIdx ix lim = true) :
    ExS Gen.prog ⟨loc, m, ro⟩
      (.ite (.un .lnot IntTy.i32 (.call 19 [fe, le]))
        (.ret (some (.const (.int IntTy.i32 0)))) .skip)
      Outcome.normal ⟨loc, m, ro⟩ := by
  have hc := evCallOptIdxOk loc m ro fe le ix lim h32 hf hl
  have hlnot := evLnotBool loc m ro _ _ (by simpa [boolVal] using hc)
  have htr : truthy (boolVal (!(GlTF.validOptIdx ix lim))) = .ok false := by
    simp [truthy_boolVal, hok]
  exact ExS.ite (a := _) (b := .skip) (bc := false) hlnot htr ExS.skip

theorem optCheckRet (loc : Locals) (m : Mem) (ro : Bool)
    (fe le : Expr) (ix : Int32) (lim : Nat) (h32 : lim < 4294967296)
    (hf : EvE Gen.prog ⟨loc, m, ro⟩ fe (.int IntTy.i32 (GlTF.wrap32 ix)))
    (hl : EvE Gen.prog ⟨loc, m, ro⟩ le (.int IntTy.u32 lim))
    (hok : GlTF.validOptIdx ix lim = false) :
    ExS Gen.prog ⟨loc, m, ro⟩
      (.ite (.un .lnot IntTy.i32 (.call 19 [fe, le]))
        (.ret (some (.const (.int IntTy.i32 0)))) .skip)
      (Outcome.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ := by
  have hc := evCallOptIdxOk loc m ro fe le ix lim h32 hf hl
  have hlnot := evLnotBool loc m ro _ _ (by simpa [boolVal] using hc)
  have htr : truthy (boolVal (!(GlTF.validOptIdx ix lim))) = .ok true := by
    simp [truthy_boolVal, hok]
  exact ExS.ite (a := _) (b := .skip) (bc := true) hlnot htr
    (ExS.ret (EvE.const (v := .int IntTy.i32 0)))

theorem indices_loop21_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block) (matbase : Loc) (matblk : Block)
    (lbase : Nat → Loc) (lblk : Nat → Block) (mo : Model)
    (nTex : Nat)
    (h0 : loc 0 = some (.ptr mp mq))
    (h1 : loc 1 = some (.int IntTy.u32 0))
    (h6 : loc 6 = some (.int IntTy.u32 nTex))
    (hm : m mp = some mblk) (hmblk : mq + 84 ≤ mblk.length)
    (hmatptr : 0 < mo.materials.length → List.take 8 (List.drop (mq + 72) mblk) =
      encodeLE 8 (ptrPack (.ptr matbase.b matbase.o)))
    (hmatbase : matbase.Ok)
    (hmatcount : List.take 4 (List.drop (mq + 80) mblk) =
      encodeLE 4 mo.materials.length)
    (hmat32 : mo.materials.length < 4294967296)
    (hntex32 : nTex < 4294967296)
    (hmatl : MaterialIdxArrayAt m matbase matblk mo.materials lbase lblk) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop21
      (if mo.materials.all (fun mat =>
          GlTF.validOptIdx mat.pbr.baseColorTexture.index nTex &&
          GlTF.validOptIdx mat.pbr.metallicRoughnessTexture.index nTex &&
          GlTF.validOptIdx mat.normalTexture.index nTex &&
          GlTF.validOptIdx mat.occlusionTexture.index nTex &&
          GlTF.validOptIdx mat.emissiveTexture.index nTex &&
          mat.lods.all (fun l => GlTF.validIdx l mo.materials.length))
       then Outcome.normal else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 0 = loc 0 := by
  let cond : Expr := .bin .lt (some IntTy.u32) (.var 1)
    (.load (.int IntTy.u32) (.field (.var 0) 80))
  let okAt : Nat → Bool := fun i =>
    match mo.materials[i]? with
    | some mat => GlTF.validOptIdx mat.pbr.baseColorTexture.index nTex &&
        GlTF.validOptIdx mat.pbr.metallicRoughnessTexture.index nTex &&
        GlTF.validOptIdx mat.normalTexture.index nTex &&
        GlTF.validOptIdx mat.occlusionTexture.index nTex &&
        GlTF.validOptIdx mat.emissiveTexture.index nTex &&
        mat.lods.all (fun l => GlTF.validIdx l mo.materials.length)
    | none => true
  let Inv : Nat → State → Prop := fun i st =>
    st.mem = m ∧ st.locals 0 = some (.ptr mp mq) ∧
      st.locals 1 = some (.int IntTy.u32 i) ∧
      st.locals 6 = some (.int IntTy.u32 nTex)
  let Keep : State → Prop := fun st =>
    st.mem = m ∧ st.locals 0 = some (.ptr mp mq)
  let fe1 : Expr := .load (.int IntTy.i32) (.field (.field (.field (.var 22) 88) 32) 0)
  let fe2 : Expr := .load (.int IntTy.i32) (.field (.field (.field (.var 22) 88) 128) 0)
  let fe3 : Expr := .load (.int IntTy.i32) (.field (.field (.var 22) 368) 0)
  let fe4 : Expr := .load (.int IntTy.i32) (.field (.field (.var 22) 456) 0)
  let fe5 : Expr := .load (.int IntTy.i32) (.field (.field (.var 22) 544) 0)
  let limE : Expr := .var 6
  let ite1 : Stmt := .ite (.un .lnot IntTy.i32 (.call 19 [fe1, limE]))
    (.ret (some (.const (.int IntTy.i32 0)))) .skip
  let ite2 : Stmt := .ite (.un .lnot IntTy.i32 (.call 19 [fe2, limE]))
    (.ret (some (.const (.int IntTy.i32 0)))) .skip
  let ite3 : Stmt := .ite (.un .lnot IntTy.i32 (.call 19 [fe3, limE]))
    (.ret (some (.const (.int IntTy.i32 0)))) .skip
  let ite4 : Stmt := .ite (.un .lnot IntTy.i32 (.call 19 [fe4, limE]))
    (.ret (some (.const (.int IntTy.i32 0)))) .skip
  let ite5 : Stmt := .ite (.un .lnot IntTy.i32 (.call 19 [fe5, limE]))
    (.ret (some (.const (.int IntTy.i32 0)))) .skip
  let set22 : Stmt := .set 22 (.index (.load .ptr (.field (.var 0) 72)) (.var 1) 696)
  let set23 : Stmt := .set 23 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))
  let tail : Stmt := .seq set23 Gen.tg3__indices_ok_loop20
  let r5 : Stmt := .seq ite5 tail
  let r4 : Stmt := .seq ite4 r5
  let r3 : Stmt := .seq ite3 r4
  let r2 : Stmt := .seq ite2 r3
  let r1 : Stmt := .seq ite1 r2
  let body : Stmt := .seq set22 r1
  have hcond : ∀ i st, i ≤ mo.materials.length → Inv i st →
      EvE Gen.prog st cond (boolVal (decide (i < mo.materials.length))) := by
    intro i st hle hInv
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1, hlc6⟩
    dsimp at hmm hlc0 hlc1 hlc6
    subst mm
    have hcnt := evFieldU32 lc m rr 0 mp mq mblk hlc0 hm 80
      mo.materials.length (by omega) hmat32 hmatcount
    exact EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 1) hlc1) hcnt
      (evalBin_lt_u32 i mo.materials.length (by omega) hmat32)
  have hbodyAny : ∀ i lc rr (hilt : i < mo.materials.length),
      lc 0 = some (.ptr mp mq) → lc 1 = some (.int IntTy.u32 i) →
      lc 6 = some (.int IntTy.u32 nTex) →
      ∃ stB, ExS Gen.prog ⟨lc, m, rr⟩ body
        (if okAt i then Outcome.normal
         else Outcome.ret (some (.int IntTy.i32 0))) stB ∧
        stB.mem = m ∧ stB.ro = rr ∧ stB.locals 0 = lc 0 ∧
        stB.locals 1 = lc 1 ∧ stB.locals 6 = lc 6 := by
    intro i lc rr hilt hlc0 hlc1 hlc6
    let mat := mo.materials[i]'hilt
    have hbase := evLoadPtrQ lc m rr 0 mp mq mblk hlc0 hm 72 matbase
      (by omega) hmatbase (hmatptr (by omega))
    have hidx : EvE Gen.prog ⟨lc, m, rr⟩
        (.index (.load .ptr (.field (.var 0) 72)) (.var 1) 696)
        (.ptr matbase.b (matbase.o + i * 696)) := by
      simpa using evIndexPtrVar lc m rr 1 matbase.b matbase.o i matblk
        (.load .ptr (.field (.var 0) 72)) 696 hbase hlc1
        (by have := hmatl.hbnd i hilt; omega) hmatl.hm
    have hset22 : ExS Gen.prog ⟨lc, m, rr⟩ set22 Outcome.normal
        ⟨lc.upd 22 (.ptr matbase.b (matbase.o + i * 696)), m, rr⟩ :=
      ExS.set (i := 22) (v := .ptr matbase.b (matbase.o + i * 696)) hidx
    let lcA := lc.upd 22 (.ptr matbase.b (matbase.o + i * 696))
    have hA22 : lcA 22 = some (.ptr matbase.b (matbase.o + i * 696)) := by simp [lcA, Locals.upd]
    have hA0 : lcA 0 = lc 0 := by simp [lcA, Locals.upd]
    have hA1 : lcA 1 = lc 1 := by simp [lcA, Locals.upd]
    have hA6 : lcA 6 = lc 6 := by simp [lcA, Locals.upd]
    have hlim6 : EvE Gen.prog ⟨lcA, m, rr⟩ limE (.int IntTy.u32 nTex) :=
      EvE.var (p := Gen.prog) (s := ⟨lcA, m, rr⟩) (i := 6) (by simpa [hA6] using hlc6)
    have hf1 := evField3Load lcA m rr 22 matbase.b (matbase.o + i * 696) matblk hA22 hmatl.hm
      88 32 0 IntTy.i32 4 (GlTF.wrap32 mat.pbr.baseColorTexture.index) rfl
      (by have := hmatl.hbnd i hilt; omega) (t3_w32 _)
      (by rw [show matbase.o + i * 696 + 88 + 32 + 0 = matbase.o + i * 696 + 120 by omega]
          simpa [mat] using hmatl.hbaseColor i hilt)
    have hf2 := evField3Load lcA m rr 22 matbase.b (matbase.o + i * 696) matblk hA22 hmatl.hm
      88 128 0 IntTy.i32 4 (GlTF.wrap32 mat.pbr.metallicRoughnessTexture.index) rfl
      (by have := hmatl.hbnd i hilt; omega) (t3_w32 _)
      (by rw [show matbase.o + i * 696 + 88 + 128 + 0 = matbase.o + i * 696 + 216 by omega]
          simpa [mat] using hmatl.hmetal i hilt)
    have hf3 := evField2Load lcA m rr 22 matbase.b (matbase.o + i * 696) matblk hA22 hmatl.hm
      368 0 IntTy.i32 4 (GlTF.wrap32 mat.normalTexture.index) rfl
      (by have := hmatl.hbnd i hilt; omega) (t3_w32 _)
      (by rw [show matbase.o + i * 696 + 368 + 0 = matbase.o + i * 696 + 368 by omega]
          simpa [mat] using hmatl.hnormal i hilt)
    have hf4 := evField2Load lcA m rr 22 matbase.b (matbase.o + i * 696) matblk hA22 hmatl.hm
      456 0 IntTy.i32 4 (GlTF.wrap32 mat.occlusionTexture.index) rfl
      (by have := hmatl.hbnd i hilt; omega) (t3_w32 _)
      (by rw [show matbase.o + i * 696 + 456 + 0 = matbase.o + i * 696 + 456 by omega]
          simpa [mat] using hmatl.hoccl i hilt)
    have hf5 := evField2Load lcA m rr 22 matbase.b (matbase.o + i * 696) matblk hA22 hmatl.hm
      544 0 IntTy.i32 4 (GlTF.wrap32 mat.emissiveTexture.index) rfl
      (by have := hmatl.hbnd i hilt; omega) (t3_w32 _)
      (by rw [show matbase.o + i * 696 + 544 + 0 = matbase.o + i * 696 + 544 by omega]
          simpa [mat] using hmatl.hemis i hilt)
    have hA0' := hA0; have hA1' := hA1; have hA6' := hA6
    by_cases hc1 : GlTF.validOptIdx mat.pbr.baseColorTexture.index nTex = true
    · have hs1 := optCheckSkip lcA m rr fe1 limE mat.pbr.baseColorTexture.index nTex
        hntex32 hf1 hlim6 hc1
      by_cases hc2 : GlTF.validOptIdx mat.pbr.metallicRoughnessTexture.index nTex = true
      · have hs2 := optCheckSkip lcA m rr fe2 limE mat.pbr.metallicRoughnessTexture.index nTex
          hntex32 hf2 hlim6 hc2
        by_cases hc3 : GlTF.validOptIdx mat.normalTexture.index nTex = true
        · have hs3 := optCheckSkip lcA m rr fe3 limE mat.normalTexture.index nTex
            hntex32 hf3 hlim6 hc3
          by_cases hc4 : GlTF.validOptIdx mat.occlusionTexture.index nTex = true
          · have hs4 := optCheckSkip lcA m rr fe4 limE mat.occlusionTexture.index nTex
              hntex32 hf4 hlim6 hc4
            by_cases hc5 : GlTF.validOptIdx mat.emissiveTexture.index nTex = true
            · have hs5 := optCheckSkip lcA m rr fe5 limE mat.emissiveTexture.index nTex
                hntex32 hf5 hlim6 hc5
              have hset23 : ExS Gen.prog ⟨lcA, m, rr⟩ set23 Outcome.normal
                  ⟨lcA.upd 23 (.int IntTy.u32 0), m, rr⟩ :=
                ExS.set (i := 23)
                  (EvE.cast (EvE.const (v := .int IntTy.i32 0)) evalCast_u32_i32_zero)
              let lcB := lcA.upd 23 (.int IntTy.u32 0)
              have hB0 : lcB 0 = some (.ptr mp mq) := by
                rw [show lcB 0 = lcA 0 from by simp [lcB, Locals.upd]]
                rw [hA0]; exact hlc0
              have hB22 : lcB 22 = some (.ptr matbase.b (matbase.o + i * 696)) := by
                rw [show lcB 22 = lcA 22 from by simp [lcB, Locals.upd]]; exact hA22
              have hB23 : lcB 23 = some (.int IntTy.u32 0) := by simp [lcB, Locals.upd]
              obtain ⟨stI, hInner, hMemI, h22I, h0I, hFrameI, hRoI⟩ :=
                indices_loop20_exs (loc := lcB) (m := m) (ro := rr)
                  (mp := mp) (mq := mq) (mblk := mblk)
                  (bp := matbase.b) (bq := matbase.o + i * 696) (blk := matblk)
                  (abase := lbase i) (ablk := lblk i)
                  (vals := mat.lods) (limv := mo.materials.length)
                  hB0 hB22 hB23 hm hmblk hmatcount hmat32 hmatl.hm
                  (by have := hmatl.hbnd i hilt; omega)
                  (by simpa [mat] using hmatl.hlptr i hilt)
                  (hmatl.hlbase i hilt)
                  (by simpa [mat] using hmatl.hlcount i hilt)
                  (by simpa [mat] using hmatl.hllen32 i hilt)
                  (by simpa [mat] using hmatl.hlarr i hilt)
              have h0I' : stI.locals 0 = lc 0 := by
                rw [hFrameI 0 (by decide)]; show lcB 0 = lc 0
                rw [show lcB 0 = lcA 0 from by simp [lcB, Locals.upd]]
                rw [hA0]
              have h1I' : stI.locals 1 = lc 1 := by
                rw [hFrameI 1 (by decide)]
                show lcB 1 = lc 1
                rw [show lcB 1 = lcA 1 from by simp [lcB, Locals.upd]]
                rw [hA1]
              have h6I' : stI.locals 6 = lc 6 := by
                rw [hFrameI 6 (by decide)]
                show lcB 6 = lc 6
                rw [show lcB 6 = lcA 6 from by simp [lcB, Locals.upd]]
                rw [hA6]
              have htail := ExS.seq hset23 hInner
              by_cases hl : mat.lods.all (fun l => GlTF.validIdx l mo.materials.length) = true
              · have hInnerN : ExS Gen.prog ⟨lcB, m, rr⟩ Gen.tg3__indices_ok_loop20
                    Outcome.normal stI := by simpa [hl] using hInner
                have htailN : ExS Gen.prog ⟨lcA, m, rr⟩ tail Outcome.normal stI :=
                  ExS.seq hset23 hInnerN
                have hR5 := ExS.seq hs5 htailN
                have hR4 := ExS.seq hs4 hR5
                have hR3 := ExS.seq hs3 hR4
                have hR2 := ExS.seq hs2 hR3
                have hR1 := ExS.seq hs1 hR2
                have hwhole := ExS.seq hset22 hR1
                have hokT : okAt i = true := by
                  simp [okAt, List.getElem?_eq_getElem hilt, mat, hc1, hc2, hc3, hc4, hc5, hl]
                exact ⟨stI, by simpa [hokT] using hwhole, hMemI, hRoI,
                  h0I', h1I', h6I'⟩
              · have hlF : mat.lods.all (fun l => GlTF.validIdx l mo.materials.length) = false :=
                  Bool.eq_false_iff.mpr hl
                have hInnerR : ExS Gen.prog ⟨lcB, m, rr⟩ Gen.tg3__indices_ok_loop20
                    (Outcome.ret (some (.int IntTy.i32 0))) stI := by simpa [hlF] using hInner
                have htailR : ExS Gen.prog ⟨lcA, m, rr⟩ tail
                    (Outcome.ret (some (.int IntTy.i32 0))) stI :=
                  ExS.seq hset23 hInnerR
                have hR5 := ExS.seq hs5 htailR
                have hR4 := ExS.seq hs4 hR5
                have hR3 := ExS.seq hs3 hR4
                have hR2 := ExS.seq hs2 hR3
                have hR1 := ExS.seq hs1 hR2
                have hwhole := ExS.seq hset22 hR1
                have hokF : okAt i = false := by
                  simp [okAt, List.getElem?_eq_getElem hilt, mat, hc1, hc2, hc3, hc4, hc5, hlF]
                exact ⟨stI, by simpa [hokF] using hwhole, hMemI, hRoI,
                  h0I', h1I', h6I'⟩
            · have hc5F : GlTF.validOptIdx mat.emissiveTexture.index nTex = false :=
                Bool.eq_false_iff.mpr hc5
              have hd5 := optCheckRet lcA m rr fe5 limE mat.emissiveTexture.index nTex
                hntex32 hf5 hlim6 hc5F
              have hR5 : ExS Gen.prog ⟨lcA, m, rr⟩ r5
                  (Outcome.ret (some (.int IntTy.i32 0))) ⟨lcA, m, rr⟩ :=
                ExS.seq_ret hd5
              have hR4 := ExS.seq hs4 hR5
              have hR3 := ExS.seq hs3 hR4
              have hR2 := ExS.seq hs2 hR3
              have hR1 := ExS.seq hs1 hR2
              have hwhole := ExS.seq hset22 hR1
              have hokF : okAt i = false := by
                simp [okAt, List.getElem?_eq_getElem hilt, mat, hc1, hc2, hc3, hc4, hc5F]
              exact ⟨⟨lcA, m, rr⟩, by simpa [hokF] using hwhole, rfl, rfl,
                hA0, hA1, hA6⟩
          · have hc4F : GlTF.validOptIdx mat.occlusionTexture.index nTex = false :=
              Bool.eq_false_iff.mpr hc4
            have hd4 := optCheckRet lcA m rr fe4 limE mat.occlusionTexture.index nTex
              hntex32 hf4 hlim6 hc4F
            have hR4 : ExS Gen.prog ⟨lcA, m, rr⟩ r4
                (Outcome.ret (some (.int IntTy.i32 0))) ⟨lcA, m, rr⟩ :=
              ExS.seq_ret hd4
            have hR3 := ExS.seq hs3 hR4
            have hR2 := ExS.seq hs2 hR3
            have hR1 := ExS.seq hs1 hR2
            have hwhole := ExS.seq hset22 hR1
            have hokF : okAt i = false := by
              simp [okAt, List.getElem?_eq_getElem hilt, mat, hc1, hc2, hc3, hc4F]
            exact ⟨⟨lcA, m, rr⟩, by simpa [hokF] using hwhole, rfl, rfl,
              hA0, hA1, hA6⟩
        · have hc3F : GlTF.validOptIdx mat.normalTexture.index nTex = false :=
            Bool.eq_false_iff.mpr hc3
          have hd3 := optCheckRet lcA m rr fe3 limE mat.normalTexture.index nTex
            hntex32 hf3 hlim6 hc3F
          have hR3 : ExS Gen.prog ⟨lcA, m, rr⟩ r3
              (Outcome.ret (some (.int IntTy.i32 0))) ⟨lcA, m, rr⟩ :=
            ExS.seq_ret hd3
          have hR2 := ExS.seq hs2 hR3
          have hR1 := ExS.seq hs1 hR2
          have hwhole := ExS.seq hset22 hR1
          have hokF : okAt i = false := by
            simp [okAt, List.getElem?_eq_getElem hilt, mat, hc1, hc2, hc3F]
          exact ⟨⟨lcA, m, rr⟩, by simpa [hokF] using hwhole, rfl, rfl,
            hA0, hA1, hA6⟩
      · have hc2F : GlTF.validOptIdx mat.pbr.metallicRoughnessTexture.index nTex = false :=
          Bool.eq_false_iff.mpr hc2
        have hd2 := optCheckRet lcA m rr fe2 limE
          mat.pbr.metallicRoughnessTexture.index nTex hntex32 hf2 hlim6 hc2F
        have hR2 : ExS Gen.prog ⟨lcA, m, rr⟩ r2
            (Outcome.ret (some (.int IntTy.i32 0))) ⟨lcA, m, rr⟩ :=
          ExS.seq_ret hd2
        have hR1 := ExS.seq hs1 hR2
        have hwhole := ExS.seq hset22 hR1
        have hokF : okAt i = false := by
          simp [okAt, List.getElem?_eq_getElem hilt, mat, hc1, hc2F]
        exact ⟨⟨lcA, m, rr⟩, by simpa [hokF] using hwhole, rfl, rfl,
          hA0, hA1, hA6⟩
    · have hc1F : GlTF.validOptIdx mat.pbr.baseColorTexture.index nTex = false :=
        Bool.eq_false_iff.mpr hc1
      have hd1 := optCheckRet lcA m rr fe1 limE mat.pbr.baseColorTexture.index nTex
        hntex32 hf1 hlim6 hc1F
      have hR1 : ExS Gen.prog ⟨lcA, m, rr⟩ r1
          (Outcome.ret (some (.int IntTy.i32 0))) ⟨lcA, m, rr⟩ :=
        ExS.seq_ret hd1
      have hwhole := ExS.seq hset22 hR1
      have hokF : okAt i = false := by
        simp [okAt, List.getElem?_eq_getElem hilt, mat, hc1F]
      exact ⟨⟨lcA, m, rr⟩, by simpa [hokF] using hwhole, rfl, rfl,
        hA0, hA1, hA6⟩
  have hok : ∀ i st, i < mo.materials.length → Inv i st → okAt i = true →
      ∃ stB stS, ExS Gen.prog st body Outcome.normal stB ∧
        ExS Gen.prog stB (incStmt 1) Outcome.normal stS ∧ Inv (i + 1) stS := by
    intro i st hilt hInv hOk
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1, hlc6⟩
    dsimp at hmm hlc0 hlc1 hlc6
    subst mm
    obtain ⟨stB, hb, hMemB, hRoB, h0B, h1B, h6B⟩ :=
      hbodyAny i lc rr hilt hlc0 hlc1 hlc6
    have hbN : ExS Gen.prog ⟨lc, m, rr⟩ body Outcome.normal stB := by
      simpa [hOk] using hb
    cases stB with
    | mk lcB mmB rrB =>
      dsimp at hMemB hRoB h0B h1B h6B
      subst mmB
      subst rrB
      have h1Bv : lcB 1 = some (.int IntTy.u32 i) := by rw [h1B]; exact hlc1
      have hstep := incStep_exs 1 lcB m rr i (by omega) (by omega) h1Bv
      refine ⟨⟨lcB, m, rr⟩, ⟨lcB.upd 1 (.int IntTy.u32 (i + 1)), m, rr⟩,
        hbN, hstep, ?_⟩
      refine ⟨rfl, ?_, ?_, ?_⟩
      · show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 0 = some (.ptr mp mq)
        rw [show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 0 = lcB 0 from by simp [Locals.upd]]
        rw [h0B]; exact hlc0
      · simp [Locals.upd]
      · show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 6 = some (.int IntTy.u32 nTex)
        rw [show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 6 = lcB 6 from by simp [Locals.upd]]
        rw [h6B]; exact hlc6
  have hfail : ∀ i st, i < mo.materials.length → Inv i st → okAt i = false →
      ∃ stF, ExS Gen.prog st body
        (Outcome.ret (some (.int IntTy.i32 0))) stF ∧ Keep stF := by
    intro i st hilt hInv hOkF
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1, hlc6⟩
    dsimp at hmm hlc0 hlc1 hlc6
    subst mm
    obtain ⟨stB, hb, hMemB, hRoB, h0B, h1B, h6B⟩ :=
      hbodyAny i lc rr hilt hlc0 hlc1 hlc6
    have hbR : ExS Gen.prog ⟨lc, m, rr⟩ body
        (Outcome.ret (some (.int IntTy.i32 0))) stB := by
      simpa [hOkF] using hb
    exact ⟨stB, hbR, hMemB, by rw [h0B]; exact hlc0⟩
  have hkeep : ∀ i st, Inv i st → Keep st := by
    intro i st hInv; exact ⟨hInv.1, hInv.2.1⟩
  have hloop := loop_exs_gen Gen.prog mo.materials.length cond body (incStmt 1)
    okAt Inv Keep hcond hok hfail hkeep 0 ⟨loc, m, ro⟩ (by omega)
    ⟨rfl, h0, h1, h6⟩
  obtain ⟨st', hL, hKeep⟩ := hloop
  have hrange : okRange okAt mo.materials.length 0 =
      mo.materials.all (fun mat =>
        GlTF.validOptIdx mat.pbr.baseColorTexture.index nTex &&
        GlTF.validOptIdx mat.pbr.metallicRoughnessTexture.index nTex &&
        GlTF.validOptIdx mat.normalTexture.index nTex &&
        GlTF.validOptIdx mat.occlusionTexture.index nTex &&
        GlTF.validOptIdx mat.emissiveTexture.index nTex &&
        mat.lods.all (fun l => GlTF.validIdx l mo.materials.length)) := by
    apply okRange_all
    intro i hi
    simp [okAt, List.getElem?_eq_getElem hi]
  have hloopEq : Gen.tg3__indices_ok_loop21 =
      .loop (.ite cond body .brk) (incStmt 1) := by
    dsimp [cond, body, set22, r1, r2, r3, r4, r5, tail, set23,
      ite1, ite2, ite3, ite4, ite5, fe1, fe2, fe3, fe4, fe5, limE, incStmt]; rfl
  refine ⟨st', ?_, hKeep.1, hKeep.2.trans h0.symm⟩
  rw [hloopEq]
  simpa [hrange] using hL


theorem idxCheckSkip (loc : Locals) (m : Mem) (ro : Bool)
    (fe le : Expr) (ix : Int32) (lim : Nat) (h32 : lim < 4294967296)
    (hf : EvE Gen.prog ⟨loc, m, ro⟩ fe (.int IntTy.i32 (GlTF.wrap32 ix)))
    (hl : EvE Gen.prog ⟨loc, m, ro⟩ le (.int IntTy.u32 lim))
    (hok : GlTF.validIdx ix lim = true) :
    ExS Gen.prog ⟨loc, m, ro⟩
      (.ite (.un .lnot IntTy.i32 (.call 18 [fe, le]))
        (.ret (some (.const (.int IntTy.i32 0)))) .skip)
      Outcome.normal ⟨loc, m, ro⟩ := by
  have hc := evCallIdxOk loc m ro fe le ix lim h32 hf hl
  have hlnot := evLnotBool loc m ro _ _ (by simpa [boolVal] using hc)
  have htr : truthy (boolVal (!(GlTF.validIdx ix lim))) = .ok false := by
    simp [truthy_boolVal, hok]
  exact ExS.ite (a := _) (b := .skip) (bc := false) hlnot htr ExS.skip

theorem idxCheckRet (loc : Locals) (m : Mem) (ro : Bool)
    (fe le : Expr) (ix : Int32) (lim : Nat) (h32 : lim < 4294967296)
    (hf : EvE Gen.prog ⟨loc, m, ro⟩ fe (.int IntTy.i32 (GlTF.wrap32 ix)))
    (hl : EvE Gen.prog ⟨loc, m, ro⟩ le (.int IntTy.u32 lim))
    (hok : GlTF.validIdx ix lim = false) :
    ExS Gen.prog ⟨loc, m, ro⟩
      (.ite (.un .lnot IntTy.i32 (.call 18 [fe, le]))
        (.ret (some (.const (.int IntTy.i32 0)))) .skip)
      (Outcome.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ := by
  have hc := evCallIdxOk loc m ro fe le ix lim h32 hf hl
  have hlnot := evLnotBool loc m ro _ _ (by simpa [boolVal] using hc)
  have htr : truthy (boolVal (!(GlTF.validIdx ix lim))) = .ok true := by
    simp [truthy_boolVal, hok]
  exact ExS.ite (a := _) (b := .skip) (bc := true) hlnot htr
    (ExS.ret (EvE.const (v := .int IntTy.i32 0)))

theorem indices_loop15_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (bp bq : Nat) (blk : Block)
    (abase : Loc) (ablk : Block)
    (ins outs : List Int32) (nAcc : Nat)
    (hBl : loc 18 = some (.ptr bp bq))
    (hCl : loc 19 = some (.int IntTy.u32 0))
    (h3 : loc 3 = some (.int IntTy.u32 nAcc))
    (hm : m bp = some blk) (hbnd : bq + 44 ≤ blk.length)
    (hbase : bq + 40 ≤ blk.length)
    (hptr : 0 < ins.length → List.take 8 (List.drop (bq + 32) blk) =
      encodeLE 8 (ptrPack (.ptr abase.b abase.o)))
    (habase : abase.Ok)
    (hcount : List.take 4 (List.drop (bq + 40) blk) =
      encodeLE 4 ins.length)
    (hcnt32 : ins.length < 4294967296)
    (hnacc32 : nAcc < 4294967296)
    (hlenIns : ins.length = outs.length)
    (harrIn : I32FieldArrayAt m abase ablk 96 0 ins)
    (harrOut : I32FieldArrayAt m abase ablk 96 4 outs) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop15
      (if ins.all (fun v => GlTF.validIdx v nAcc) &&
          outs.all (fun v => GlTF.validIdx v nAcc)
       then Outcome.normal else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 18 = some (.ptr bp bq) ∧
      (∀ j, j ≠ 19 → st'.locals j = loc j) ∧ st'.ro = ro := by
  let cond : Expr := .bin .lt (some IntTy.u32) (.var 19)
    (.load (.int IntTy.u32) (.field (.var 18) 40))
  let fld0 : Expr := .field (.index (.load .ptr (.field (.var 18) 32)) (.var 19) 96) 0
  let fld4 : Expr := .field (.index (.load .ptr (.field (.var 18) 32)) (.var 19) 96) 4
  let fe1 : Expr := .load (.int IntTy.i32) fld0
  let fe2 : Expr := .load (.int IntTy.i32) fld4
  let limE : Expr := .var 3
  let ite1 : Stmt := .ite (.un .lnot IntTy.i32 (.call 18 [fe1, limE]))
    (.ret (some (.const (.int IntTy.i32 0)))) .skip
  let ite2 : Stmt := .ite (.un .lnot IntTy.i32 (.call 18 [fe2, limE]))
    (.ret (some (.const (.int IntTy.i32 0)))) .skip
  let body : Stmt := .seq ite1 ite2
  let okAt : Nat → Bool := fun i =>
    match ins[i]?, outs[i]? with
    | some a, some b => GlTF.validIdx a nAcc && GlTF.validIdx b nAcc
    | _, _ => true
  let Inv : Nat → State → Prop := fun i st =>
    st.mem = m ∧ st.locals 18 = some (.ptr bp bq) ∧
      st.locals 19 = some (.int IntTy.u32 i) ∧
      st.locals 3 = some (.int IntTy.u32 nAcc) ∧
      (∀ j, j ≠ 19 → st.locals j = loc j) ∧ st.ro = ro
  let Keep : State → Prop := fun st =>
    st.mem = m ∧ st.locals 18 = some (.ptr bp bq) ∧
      (∀ j, j ≠ 19 → st.locals j = loc j) ∧ st.ro = ro
  have hcond : ∀ i st, i ≤ ins.length → Inv i st →
      EvE Gen.prog st cond (boolVal (decide (i < ins.length))) := by
    intro i st hle hInv
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hbls, hcls, h3s, hfr, hro⟩
    dsimp at hmm hbls hcls h3s hro
    subst mm
    have hcnt := evFieldU32 lc m rr 18 bp bq blk hbls hm 40 ins.length
      (by omega) hcnt32 hcount
    exact EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 19) hcls) hcnt
      (evalBin_lt_u32 i ins.length (by omega) hcnt32)
  have hbodyAny : ∀ i lc rr (hilt : i < ins.length),
      lc 18 = some (.ptr bp bq) → lc 19 = some (.int IntTy.u32 i) →
      lc 3 = some (.int IntTy.u32 nAcc) →
      ∃ stB, ExS Gen.prog ⟨lc, m, rr⟩ body
        (if okAt i then Outcome.normal
         else Outcome.ret (some (.int IntTy.i32 0))) stB ∧
        stB.mem = m ∧ stB.locals 18 = lc 18 ∧ stB.locals 19 = lc 19 ∧
        stB.locals 3 = lc 3 ∧ (∀ j, j ≠ 19 → stB.locals j = lc j) ∧
        stB.ro = rr := by
    intro i lc rr hilt hlc18 hlc19 hlc3
    have hbase : EvE Gen.prog ⟨lc, m, rr⟩
        (.load .ptr (.field (.var 18) 32)) (.ptr abase.b abase.o) :=
      evLoadPtrQ lc m rr 18 bp bq blk hlc18 hm 32 abase
        (by omega) habase (hptr (by omega))
    have hf1 := evLoadI32IndexField lc m rr
      (.load .ptr (.field (.var 18) 32)) abase.b abase.o 96 0 i 19
      (GlTF.wrap32 (ins[i]'hilt)) ablk hbase hlc19 harrIn.hm
      (by have := harrIn.hbnd i hilt; omega) (t3_w32 (ins[i]'hilt))
      (by simpa using harrIn.hval i hilt)
    have hf2 : EvE Gen.prog ⟨lc, m, rr⟩ fe2
        (.int IntTy.i32 (GlTF.wrap32 (outs[i]'(by omega)))) := by
      have ho := evLoadI32IndexField lc m rr
        (.load .ptr (.field (.var 18) 32)) abase.b abase.o 96 4 i 19
        (GlTF.wrap32 (outs[i]'(by omega))) ablk hbase hlc19 harrOut.hm
        (by have := harrOut.hbnd i (by omega); omega) (t3_w32 (outs[i]'(by omega)))
        (by simpa using harrOut.hval i (by omega))
      simpa [fe2, fld4] using ho
    have hlimE : EvE Gen.prog ⟨lc, m, rr⟩ limE (.int IntTy.u32 nAcc) :=
      EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 3) hlc3
    have hf1' : EvE Gen.prog ⟨lc, m, rr⟩ fe1
        (.int IntTy.i32 (GlTF.wrap32 (ins[i]'hilt))) := by simpa [fe1, fld0] using hf1
    by_cases hc1 : GlTF.validIdx (ins[i]'hilt) nAcc = true
    · have hs1 := idxCheckSkip lc m rr fe1 limE (ins[i]'hilt) nAcc hnacc32 hf1' hlimE hc1
      by_cases hc2 : GlTF.validIdx (outs[i]'(by omega)) nAcc = true
      · have hs2 := idxCheckSkip lc m rr fe2 limE (outs[i]'(by omega)) nAcc
          hnacc32 hf2 hlimE hc2
        have hboth := ExS.seq hs1 hs2
        have hokT : okAt i = true := by
          have ho : outs[i]? = some (outs[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
          simp [okAt, List.getElem?_eq_getElem hilt, ho, hc1, hc2]
        exact ⟨⟨lc, m, rr⟩, by simpa [hokT] using hboth, rfl, rfl, rfl, rfl,
          fun j hj => rfl, rfl⟩
      · have hc2F := Bool.eq_false_iff.mpr hc2
        have hd2 := idxCheckRet lc m rr fe2 limE (outs[i]'(by omega)) nAcc
          hnacc32 hf2 hlimE hc2F
        have hseq := ExS.seq hs1 hd2
        have hokF : okAt i = false := by
          have ho : outs[i]? = some (outs[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
          simp [okAt, List.getElem?_eq_getElem hilt, ho, hc1, hc2F]
        exact ⟨⟨lc, m, rr⟩, by simpa [hokF] using hseq, rfl, rfl, rfl, rfl,
          fun j hj => rfl, rfl⟩
    · have hc1F := Bool.eq_false_iff.mpr hc1
      have hd1 := idxCheckRet lc m rr fe1 limE (ins[i]'hilt) nAcc hnacc32 hf1' hlimE hc1F
      have hseq : ExS Gen.prog ⟨lc, m, rr⟩ body
          (Outcome.ret (some (.int IntTy.i32 0))) ⟨lc, m, rr⟩ :=
        ExS.seq_ret hd1
      have hokF : okAt i = false := by
        have ho : outs[i]? = some (outs[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
        simp [okAt, List.getElem?_eq_getElem hilt, ho, hc1F]
      exact ⟨⟨lc, m, rr⟩, by simpa [hokF] using hseq, rfl, rfl, rfl, rfl,
        fun j hj => rfl, rfl⟩
  have hok : ∀ i st, i < ins.length → Inv i st → okAt i = true →
      ∃ stB stS, ExS Gen.prog st body Outcome.normal stB ∧
        ExS Gen.prog stB (incStmt 19) Outcome.normal stS ∧ Inv (i + 1) stS := by
    intro i st hilt hInv hOk
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hbls, hcls, h3s, hfr, hro⟩
    dsimp at hmm hbls hcls h3s hro
    subst mm
    obtain ⟨stB, hb, hMemB, h18B, h19B, h3B, hfrB, hroB⟩ :=
      hbodyAny i lc rr hilt hbls hcls h3s
    have hbN : ExS Gen.prog ⟨lc, m, rr⟩ body Outcome.normal stB := by
      simpa [hOk] using hb
    cases stB with
    | mk lcB mmB rrB =>
      dsimp at hMemB h18B h19B h3B hfrB hroB
      subst mmB
      subst rrB
      have h19v : lcB 19 = some (.int IntTy.u32 i) := by rw [h19B]; exact hcls
      have hstep := incStep_exs 19 lcB m rr i (by omega) (by omega) h19v
      refine ⟨⟨lcB, m, rr⟩, ⟨lcB.upd 19 (.int IntTy.u32 (i + 1)), m, rr⟩,
        hbN, hstep, ?_⟩
      refine ⟨rfl, ?_, ?_, ?_, ?_, hro⟩
      · show (lcB.upd 19 (.int IntTy.u32 (i + 1))) 18 = some (.ptr bp bq)
        rw [show (lcB.upd 19 (.int IntTy.u32 (i + 1))) 18 = lcB 18 from by simp [Locals.upd]]
        rw [h18B]; exact hbls
      · simp [Locals.upd]
      · show (lcB.upd 19 (.int IntTy.u32 (i + 1))) 3 = some (.int IntTy.u32 nAcc)
        rw [show (lcB.upd 19 (.int IntTy.u32 (i + 1))) 3 = lcB 3 from by simp [Locals.upd]]
        rw [h3B]; exact h3s
      · intro j hj
        show (lcB.upd 19 (.int IntTy.u32 (i + 1))) j = loc j
        rw [show (lcB.upd 19 (.int IntTy.u32 (i + 1))) j = lcB j from by
          simp [Locals.upd, hj]]
        rw [hfrB j hj]; exact hfr j hj
  have hfail : ∀ i st, i < ins.length → Inv i st → okAt i = false →
      ∃ stF, ExS Gen.prog st body
        (Outcome.ret (some (.int IntTy.i32 0))) stF ∧ Keep stF := by
    intro i st hilt hInv hOkF
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hbls, hcls, h3s, hfr, hro⟩
    dsimp at hmm hbls hcls h3s hro
    subst mm
    obtain ⟨stB, hb, hMemB, h18B, h19B, h3B, hfrB, hroB⟩ :=
      hbodyAny i lc rr hilt hbls hcls h3s
    have hbR : ExS Gen.prog ⟨lc, m, rr⟩ body
        (Outcome.ret (some (.int IntTy.i32 0))) stB := by
      simpa [hOkF] using hb
    exact ⟨stB, hbR, hMemB, by rw [h18B]; exact hbls,
      fun j hj => (hfrB j hj).trans (hfr j hj), hroB.trans hro⟩
  have hkeep : ∀ i st, Inv i st → Keep st := by
    intro i st hInv; exact ⟨hInv.1, hInv.2.1, hInv.2.2.2.2.1, hInv.2.2.2.2.2⟩
  have hloop := loop_exs_gen Gen.prog ins.length cond body (incStmt 19)
    okAt Inv Keep hcond hok hfail hkeep 0 ⟨loc, m, ro⟩ (by omega)
    ⟨rfl, hBl, hCl, h3, fun j hj => by show loc j = loc j; rfl, rfl⟩
  obtain ⟨st', hL, hKeep⟩ := hloop
  have hrange : okRange okAt ins.length 0 =
      (ins.all (fun v => GlTF.validIdx v nAcc) &&
       outs.all (fun v => GlTF.validIdx v nAcc)) := by
    exact okRange_all2 ins outs
      (fun v => GlTF.validIdx v nAcc) (fun v => GlTF.validIdx v nAcc) okAt
      hlenIns (by
        intro i hi
        have ho : outs[i]? = some (outs[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
        simp [okAt, List.getElem?_eq_getElem hi, ho])
  refine ⟨st', ?_, hKeep.1, hKeep.2.1, hKeep.2.2.1, hKeep.2.2.2⟩
  have hloopEq : Gen.tg3__indices_ok_loop15 =
      .loop (.ite cond body .brk) (incStmt 19) := by
    dsimp [cond, body, ite1, ite2, fe1, fe2, fld0, fld4, limE, incStmt]; rfl
  rw [hloopEq]
  simpa [hrange] using hL


theorem indices_loop14_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (bp bq : Nat) (blk : Block)
    (cbase : Loc) (cblk : Block)
    (ins outs : List Int32) (nSamplers nNodes : Nat)
    (hBl : loc 18 = some (.ptr bp bq))
    (hCl : loc 19 = some (.int IntTy.u32 0))
    (h5 : loc 5 = some (.int IntTy.u32 nNodes))
    (hm : m bp = some blk) (hbnd : bq + 44 ≤ blk.length)
    (hbase : bq + 40 ≤ blk.length)
    (hptr : 0 < ins.length → List.take 8 (List.drop (bq + 16) blk) =
      encodeLE 8 (ptrPack (.ptr cbase.b cbase.o)))
    (hcbase : cbase.Ok)
    (hchcount : List.take 4 (List.drop (bq + 24) blk) =
      encodeLE 4 ins.length)
    (hch32 : ins.length < 4294967296)
    (hsamcount : List.take 4 (List.drop (bq + 40) blk) =
      encodeLE 4 nSamplers)
    (hsam32 : nSamplers < 4294967296)
    (hnnode32 : nNodes < 4294967296)
    (hlenIns : ins.length = outs.length)
    (harrS : I32FieldArrayAt m cbase cblk 176 0 ins)
    (harrT : I32FieldArrayAt m cbase cblk 176 8 outs) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop14
      (if ins.all (fun v => GlTF.validIdx v nSamplers) &&
          outs.all (fun v => GlTF.validOptIdx v nNodes)
       then Outcome.normal else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 18 = some (.ptr bp bq) ∧
      (∀ j, j ≠ 19 → st'.locals j = loc j) ∧ st'.ro = ro := by
  let cond : Expr := .bin .lt (some IntTy.u32) (.var 19)
    (.load (.int IntTy.u32) (.field (.var 18) 24))
  let fld0 : Expr := .field (.index (.load .ptr (.field (.var 18) 16)) (.var 19) 176) 0
  let fld8 : Expr := .field (.field (.index (.load .ptr (.field (.var 18) 16)) (.var 19) 176) 8) 0
  let fe1 : Expr := .load (.int IntTy.i32) fld0
  let fe2 : Expr := .load (.int IntTy.i32) fld8
  let limE1 : Expr := .load (.int IntTy.u32) (.field (.var 18) 40)
  let limE2 : Expr := .var 5
  let ite1 : Stmt := .ite (.un .lnot IntTy.i32 (.call 18 [fe1, limE1]))
    (.ret (some (.const (.int IntTy.i32 0)))) .skip
  let ite2 : Stmt := .ite (.un .lnot IntTy.i32 (.call 19 [fe2, limE2]))
    (.ret (some (.const (.int IntTy.i32 0)))) .skip
  let body : Stmt := .seq ite1 ite2
  let okAt : Nat → Bool := fun i =>
    match ins[i]?, outs[i]? with
    | some a, some b => GlTF.validIdx a nSamplers && GlTF.validOptIdx b nNodes
    | _, _ => true
  let Inv : Nat → State → Prop := fun i st =>
    st.mem = m ∧ st.locals 18 = some (.ptr bp bq) ∧
      st.locals 19 = some (.int IntTy.u32 i) ∧
      st.locals 5 = some (.int IntTy.u32 nNodes) ∧
      (∀ j, j ≠ 19 → st.locals j = loc j) ∧ st.ro = ro
  let Keep : State → Prop := fun st =>
    st.mem = m ∧ st.locals 18 = some (.ptr bp bq) ∧
      (∀ j, j ≠ 19 → st.locals j = loc j) ∧ st.ro = ro
  have hcond : ∀ i st, i ≤ ins.length → Inv i st →
      EvE Gen.prog st cond (boolVal (decide (i < ins.length))) := by
    intro i st hle hInv
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hbls, hcls, h5s, hfr, hro⟩
    dsimp at hmm hbls hcls h5s hro
    subst mm
    have hcnt := evFieldU32 lc m rr 18 bp bq blk hbls hm 24 ins.length
      (by omega) hch32 hchcount
    exact EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 19) hcls) hcnt
      (evalBin_lt_u32 i ins.length (by omega) hch32)
  have hbodyAny : ∀ i lc rr (hilt : i < ins.length),
      lc 18 = some (.ptr bp bq) → lc 19 = some (.int IntTy.u32 i) →
      lc 5 = some (.int IntTy.u32 nNodes) →
      ∃ stB, ExS Gen.prog ⟨lc, m, rr⟩ body
        (if okAt i then Outcome.normal
         else Outcome.ret (some (.int IntTy.i32 0))) stB ∧
        stB.mem = m ∧ stB.locals 18 = lc 18 ∧ stB.locals 19 = lc 19 ∧
        stB.locals 5 = lc 5 ∧ (∀ j, j ≠ 19 → stB.locals j = lc j) ∧
        stB.ro = rr := by
    intro i lc rr hilt hlc18 hlc19 hlc5
    have hbase : EvE Gen.prog ⟨lc, m, rr⟩
        (.load .ptr (.field (.var 18) 16)) (.ptr cbase.b cbase.o) :=
      evLoadPtrQ lc m rr 18 bp bq blk hlc18 hm 16 cbase
        (by omega) hcbase (hptr (by omega))
    have hf1 : EvE Gen.prog ⟨lc, m, rr⟩ fe1
        (.int IntTy.i32 (GlTF.wrap32 (ins[i]'hilt))) := by
      have h := evLoadI32IndexField lc m rr
        (.load .ptr (.field (.var 18) 16)) cbase.b cbase.o 176 0 i 19
        (GlTF.wrap32 (ins[i]'hilt)) cblk hbase hlc19 harrS.hm
        (by have := harrS.hbnd i hilt; omega) (t3_w32 (ins[i]'hilt))
        (by simpa using harrS.hval i hilt)
      simpa [fe1, fld0] using h
    have hf2 : EvE Gen.prog ⟨lc, m, rr⟩ fe2
        (.int IntTy.i32 (GlTF.wrap32 (outs[i]'(by omega)))) := by
      have hidx : EvE Gen.prog ⟨lc, m, rr⟩
          (.index (.load .ptr (.field (.var 18) 16)) (.var 19) 176)
          (.ptr cbase.b (cbase.o + i * 176)) := by
        simpa using evIndexPtrVar lc m rr 19 cbase.b cbase.o i cblk
          (.load .ptr (.field (.var 18) 16)) 176 hbase hlc19
          (by have := harrT.hbnd i (by omega); omega) harrT.hm
      have hf8 : EvE Gen.prog ⟨lc, m, rr⟩
          (.field (.index (.load .ptr (.field (.var 18) 16)) (.var 19) 176) 8)
          (.ptr cbase.b (cbase.o + i * 176 + 8)) := by
        refine EvE.field hidx ?_
        simp [ptrAddN, harrT.hm,
          show cbase.o + i * 176 + 8 ≤ cblk.length by have := harrT.hbnd i (by omega); omega]
      have hf80 : EvE Gen.prog ⟨lc, m, rr⟩ fld8
          (.ptr cbase.b (cbase.o + i * 176 + 8 + 0)) := by
        refine EvE.field hf8 ?_
        simp [fld8, ptrAddN, harrT.hm,
          show cbase.o + i * 176 + 8 + 0 ≤ cblk.length by have := harrT.hbnd i (by omega); omega]
      have h := evLoadIntAt lc m rr fld8 cbase.b (cbase.o + i * 176 + 8 + 0) cblk
        IntTy.i32 4 (GlTF.wrap32 (outs[i]'(by omega))) hf80 rfl harrT.hm
        (by have := harrT.hbnd i (by omega); omega) (t3_w32 (outs[i]'(by omega)))
        (by simpa using harrT.hval i (by omega))
      simpa [fe2] using h
    have hlimE1 : EvE Gen.prog ⟨lc, m, rr⟩ limE1 (.int IntTy.u32 nSamplers) :=
      evFieldU32 lc m rr 18 bp bq blk hlc18 hm 40 nSamplers
        (by omega) hsam32 hsamcount
    have hlimE2 : EvE Gen.prog ⟨lc, m, rr⟩ limE2 (.int IntTy.u32 nNodes) :=
      EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 5) hlc5
    by_cases hc1 : GlTF.validIdx (ins[i]'hilt) nSamplers = true
    · have hs1 := idxCheckSkip lc m rr fe1 limE1 (ins[i]'hilt) nSamplers
        hsam32 hf1 hlimE1 hc1
      by_cases hc2 : GlTF.validOptIdx (outs[i]'(by omega)) nNodes = true
      · have hs2 := optCheckSkip lc m rr fe2 limE2 (outs[i]'(by omega)) nNodes
          hnnode32 hf2 hlimE2 hc2
        have hboth := ExS.seq hs1 hs2
        have hokT : okAt i = true := by
          have ho : outs[i]? = some (outs[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
          simp [okAt, List.getElem?_eq_getElem hilt, ho, hc1, hc2]
        exact ⟨⟨lc, m, rr⟩, by simpa [hokT] using hboth, rfl, rfl, rfl, rfl,
          fun j hj => rfl, rfl⟩
      · have hc2F := Bool.eq_false_iff.mpr hc2
        have hd2 := optCheckRet lc m rr fe2 limE2 (outs[i]'(by omega)) nNodes
          hnnode32 hf2 hlimE2 hc2F
        have hseq := ExS.seq hs1 hd2
        have hokF : okAt i = false := by
          have ho : outs[i]? = some (outs[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
          simp [okAt, List.getElem?_eq_getElem hilt, ho, hc1, hc2F]
        exact ⟨⟨lc, m, rr⟩, by simpa [hokF] using hseq, rfl, rfl, rfl, rfl,
          fun j hj => rfl, rfl⟩
    · have hc1F := Bool.eq_false_iff.mpr hc1
      have hd1 := idxCheckRet lc m rr fe1 limE1 (ins[i]'hilt) nSamplers
        hsam32 hf1 hlimE1 hc1F
      have hseq : ExS Gen.prog ⟨lc, m, rr⟩ body
          (Outcome.ret (some (.int IntTy.i32 0))) ⟨lc, m, rr⟩ :=
        ExS.seq_ret hd1
      have hokF : okAt i = false := by
        have ho : outs[i]? = some (outs[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
        simp [okAt, List.getElem?_eq_getElem hilt, ho, hc1F]
      exact ⟨⟨lc, m, rr⟩, by simpa [hokF] using hseq, rfl, rfl, rfl, rfl,
        fun j hj => rfl, rfl⟩
  have hok : ∀ i st, i < ins.length → Inv i st → okAt i = true →
      ∃ stB stS, ExS Gen.prog st body Outcome.normal stB ∧
        ExS Gen.prog stB (incStmt 19) Outcome.normal stS ∧ Inv (i + 1) stS := by
    intro i st hilt hInv hOk
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hbls, hcls, h5s, hfr, hro⟩
    dsimp at hmm hbls hcls h5s hro
    subst mm
    obtain ⟨stB, hb, hMemB, h18B, h19B, h5B, hfrB, hroB⟩ :=
      hbodyAny i lc rr hilt hbls hcls h5s
    have hbN : ExS Gen.prog ⟨lc, m, rr⟩ body Outcome.normal stB := by
      simpa [hOk] using hb
    cases stB with
    | mk lcB mmB rrB =>
      dsimp at hMemB h18B h19B h5B hfrB hroB
      subst mmB
      subst rrB
      have h19v : lcB 19 = some (.int IntTy.u32 i) := by rw [h19B]; exact hcls
      have hstep := incStep_exs 19 lcB m rr i (by omega) (by omega) h19v
      refine ⟨⟨lcB, m, rr⟩, ⟨lcB.upd 19 (.int IntTy.u32 (i + 1)), m, rr⟩,
        hbN, hstep, ?_⟩
      refine ⟨rfl, ?_, ?_, ?_, ?_, hro⟩
      · show (lcB.upd 19 (.int IntTy.u32 (i + 1))) 18 = some (.ptr bp bq)
        rw [show (lcB.upd 19 (.int IntTy.u32 (i + 1))) 18 = lcB 18 from by simp [Locals.upd]]
        rw [h18B]; exact hbls
      · simp [Locals.upd]
      · show (lcB.upd 19 (.int IntTy.u32 (i + 1))) 5 = some (.int IntTy.u32 nNodes)
        rw [show (lcB.upd 19 (.int IntTy.u32 (i + 1))) 5 = lcB 5 from by simp [Locals.upd]]
        rw [h5B]; exact h5s
      · intro j hj
        show (lcB.upd 19 (.int IntTy.u32 (i + 1))) j = loc j
        rw [show (lcB.upd 19 (.int IntTy.u32 (i + 1))) j = lcB j from by
          simp [Locals.upd, hj]]
        rw [hfrB j hj]; exact hfr j hj
  have hfail : ∀ i st, i < ins.length → Inv i st → okAt i = false →
      ∃ stF, ExS Gen.prog st body
        (Outcome.ret (some (.int IntTy.i32 0))) stF ∧ Keep stF := by
    intro i st hilt hInv hOkF
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hbls, hcls, h5s, hfr, hro⟩
    dsimp at hmm hbls hcls h5s hro
    subst mm
    obtain ⟨stB, hb, hMemB, h18B, h19B, h5B, hfrB, hroB⟩ :=
      hbodyAny i lc rr hilt hbls hcls h5s
    have hbR : ExS Gen.prog ⟨lc, m, rr⟩ body
        (Outcome.ret (some (.int IntTy.i32 0))) stB := by
      simpa [hOkF] using hb
    exact ⟨stB, hbR, hMemB, by rw [h18B]; exact hbls,
      fun j hj => (hfrB j hj).trans (hfr j hj), hroB.trans hro⟩
  have hkeep : ∀ i st, Inv i st → Keep st := by
    intro i st hInv; exact ⟨hInv.1, hInv.2.1, hInv.2.2.2.2.1, hInv.2.2.2.2.2⟩
  have hloop := loop_exs_gen Gen.prog ins.length cond body (incStmt 19)
    okAt Inv Keep hcond hok hfail hkeep 0 ⟨loc, m, ro⟩ (by omega)
    ⟨rfl, hBl, hCl, h5, fun j hj => by show loc j = loc j; rfl, rfl⟩
  obtain ⟨st', hL, hKeep⟩ := hloop
  have hrange : okRange okAt ins.length 0 =
      (ins.all (fun v => GlTF.validIdx v nSamplers) &&
       outs.all (fun v => GlTF.validOptIdx v nNodes)) := by
    exact okRange_all2 ins outs
      (fun v => GlTF.validIdx v nSamplers) (fun v => GlTF.validOptIdx v nNodes) okAt
      hlenIns (by
        intro i hi
        have ho : outs[i]? = some (outs[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
        simp [okAt, List.getElem?_eq_getElem hi, ho])
  refine ⟨st', ?_, hKeep.1, hKeep.2.1, hKeep.2.2.1, hKeep.2.2.2⟩
  have hloopEq : Gen.tg3__indices_ok_loop14 =
      .loop (.ite cond body .brk) (incStmt 19) := by
    unfold Gen.tg3__indices_ok_loop14
    dsimp [cond, body, ite1, ite2, fe1, fe2, fld0, fld8, limE1, limE2, incStmt]
    rfl
  rw [hloopEq]
  simpa [hrange] using hL


theorem List.all_and {α : Type} (l : List α) (p q : α → Bool) :
    l.all (fun a => p a && q a) = (l.all p && l.all q) := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.all_cons, ih, Bool.and_assoc, Bool.and_left_comm]

structure AnimationIdxArrayAt (m : Mem) (base : Loc) (blk : Block)
    (anms : List Animation)
    (cbase : Nat → Loc) (cblk : Nat → Block)
    (sbase : Nat → Loc) (sblk : Nat → Block) : Prop where
  hm : m base.b = some blk
  hbnd : ∀ i (hi : i < anms.length), base.o + i * 120 + 44 ≤ blk.length
  hchptr : ∀ i (hi : i < anms.length),
    0 < anms[i].channels.length → List.take 8 (List.drop (base.o + i * 120 + 16) blk) =
      encodeLE 8 (ptrPack (.ptr (cbase i).b (cbase i).o))
  hchbase : ∀ i (hi : i < anms.length), (cbase i).Ok
  hchcount : ∀ i (hi : i < anms.length),
    List.take 4 (List.drop (base.o + i * 120 + 24) blk) =
      encodeLE 4 anms[i].channels.length
  hchlen32 : ∀ i (hi : i < anms.length), anms[i].channels.length < 4294967296
  hchS : ∀ i (hi : i < anms.length),
    I32FieldArrayAt m (cbase i) (cblk i) 176 0
      (anms[i].channels.map (fun ch => ch.sampler))
  hchT : ∀ i (hi : i < anms.length),
    I32FieldArrayAt m (cbase i) (cblk i) 176 8
      (anms[i].channels.map (fun ch => ch.targetNode))
  hsamptr : ∀ i (hi : i < anms.length),
    0 < anms[i].samplers.length → List.take 8 (List.drop (base.o + i * 120 + 32) blk) =
      encodeLE 8 (ptrPack (.ptr (sbase i).b (sbase i).o))
  hsambase : ∀ i (hi : i < anms.length), (sbase i).Ok
  hsamcount : ∀ i (hi : i < anms.length),
    List.take 4 (List.drop (base.o + i * 120 + 40) blk) =
      encodeLE 4 anms[i].samplers.length
  hsamlen32 : ∀ i (hi : i < anms.length), anms[i].samplers.length < 4294967296
  hsamIn : ∀ i (hi : i < anms.length),
    I32FieldArrayAt m (sbase i) (sblk i) 96 0
      (anms[i].samplers.map (fun s => s.input))
  hsamOut : ∀ i (hi : i < anms.length),
    I32FieldArrayAt m (sbase i) (sblk i) 96 4
      (anms[i].samplers.map (fun s => s.output))

theorem indices_loop16_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block) (anbase : Loc) (anblk : Block)
    (cbase : Nat → Loc) (cblk : Nat → Block)
    (sbase : Nat → Loc) (sblk : Nat → Block) (mo : Model)
    (nAcc nNodes : Nat)
    (h0 : loc 0 = some (.ptr mp mq))
    (h1 : loc 1 = some (.int IntTy.u32 0))
    (h3 : loc 3 = some (.int IntTy.u32 nAcc))
    (h5 : loc 5 = some (.int IntTy.u32 nNodes))
    (hm : m mp = some mblk) (hmblk : mq + 36 ≤ mblk.length)
    (hanptr : 0 < mo.animations.length → List.take 8 (List.drop (mq + 24) mblk) =
      encodeLE 8 (ptrPack (.ptr anbase.b anbase.o)))
    (hanbase : anbase.Ok)
    (hancount : List.take 4 (List.drop (mq + 32) mblk) =
      encodeLE 4 mo.animations.length)
    (han32 : mo.animations.length < 4294967296)
    (hnacc32 : nAcc < 4294967296)
    (hnnodes32 : nNodes < 4294967296)
    (hanims : AnimationIdxArrayAt m anbase anblk mo.animations cbase cblk sbase sblk) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop16
      (if mo.animations.all (fun an =>
          an.channels.all (fun ch =>
            GlTF.validIdx ch.sampler an.samplers.length &&
            GlTF.validOptIdx ch.targetNode nNodes) &&
          an.samplers.all (fun s =>
            GlTF.validIdx s.input nAcc && GlTF.validIdx s.output nAcc))
       then Outcome.normal else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 0 = loc 0 := by
  let cond : Expr := .bin .lt (some IntTy.u32) (.var 1)
    (.load (.int IntTy.u32) (.field (.var 0) 32))
  let okAt : Nat → Bool := fun i =>
    match mo.animations[i]? with
    | some an =>
        an.channels.all (fun ch =>
          GlTF.validIdx ch.sampler an.samplers.length &&
          GlTF.validOptIdx ch.targetNode nNodes) &&
        an.samplers.all (fun s =>
          GlTF.validIdx s.input nAcc && GlTF.validIdx s.output nAcc)
    | none => true
  let Inv : Nat → State → Prop := fun i st =>
    st.mem = m ∧ st.locals 0 = some (.ptr mp mq) ∧
      st.locals 1 = some (.int IntTy.u32 i) ∧
      st.locals 3 = some (.int IntTy.u32 nAcc) ∧
      st.locals 5 = some (.int IntTy.u32 nNodes)
  let Keep : State → Prop := fun st =>
    st.mem = m ∧ st.locals 0 = some (.ptr mp mq)
  let set18 : Stmt := .set 18 (.index (.load .ptr (.field (.var 0) 24)) (.var 1) 120)
  let set19 : Stmt := .set 19 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))
  let part1 : Stmt := .seq set19 Gen.tg3__indices_ok_loop14
  let part2 : Stmt := .seq set19 Gen.tg3__indices_ok_loop15
  let body : Stmt := .seq set18 (.seq part1 part2)
  have hcond : ∀ i st, i ≤ mo.animations.length → Inv i st →
      EvE Gen.prog st cond (boolVal (decide (i < mo.animations.length))) := by
    intro i st hle hInv
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1, hlc3, hlc5⟩
    dsimp at hmm hlc0 hlc1 hlc3 hlc5
    subst mm
    have hcnt := evFieldU32 lc m rr 0 mp mq mblk hlc0 hm 32
      mo.animations.length (by omega) han32 hancount
    exact EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 1) hlc1) hcnt
      (evalBin_lt_u32 i mo.animations.length (by omega) han32)
  have hbodyAny : ∀ i lc rr (hilt : i < mo.animations.length),
      lc 0 = some (.ptr mp mq) → lc 1 = some (.int IntTy.u32 i) →
      lc 3 = some (.int IntTy.u32 nAcc) → lc 5 = some (.int IntTy.u32 nNodes) →
      ∃ stB, ExS Gen.prog ⟨lc, m, rr⟩ body
        (if okAt i then Outcome.normal
         else Outcome.ret (some (.int IntTy.i32 0))) stB ∧
        stB.mem = m ∧ stB.ro = rr ∧ stB.locals 0 = lc 0 ∧
        stB.locals 1 = lc 1 ∧ stB.locals 3 = lc 3 ∧ stB.locals 5 = lc 5 := by
    intro i lc rr hilt hlc0 hlc1 hlc3 hlc5
    let an := mo.animations[i]'hilt
    have hbase := evLoadPtrQ lc m rr 0 mp mq mblk hlc0 hm 24 anbase
      (by omega) hanbase (hanptr (by omega))
    have hidx : EvE Gen.prog ⟨lc, m, rr⟩
        (.index (.load .ptr (.field (.var 0) 24)) (.var 1) 120)
        (.ptr anbase.b (anbase.o + i * 120)) := by
      simpa using evIndexPtrVar lc m rr 1 anbase.b anbase.o i anblk
        (.load .ptr (.field (.var 0) 24)) 120 hbase hlc1
        (by have := hanims.hbnd i hilt; omega) hanims.hm
    have hset18 : ExS Gen.prog ⟨lc, m, rr⟩ set18 Outcome.normal
        ⟨lc.upd 18 (.ptr anbase.b (anbase.o + i * 120)), m, rr⟩ :=
      ExS.set (i := 18) (v := .ptr anbase.b (anbase.o + i * 120)) hidx
    let lcA := lc.upd 18 (.ptr anbase.b (anbase.o + i * 120))
    have hA18 : lcA 18 = some (.ptr anbase.b (anbase.o + i * 120)) := by simp [lcA, Locals.upd]
    have hset19A : ExS Gen.prog ⟨lcA, m, rr⟩ set19 Outcome.normal
        ⟨lcA.upd 19 (.int IntTy.u32 0), m, rr⟩ :=
      ExS.set (i := 19)
        (EvE.cast (EvE.const (v := .int IntTy.i32 0)) evalCast_u32_i32_zero)
    let lcB := lcA.upd 19 (.int IntTy.u32 0)
    have hB18 : lcB 18 = some (.ptr anbase.b (anbase.o + i * 120)) := by
      rw [show lcB 18 = lcA 18 from by simp [lcB, Locals.upd]]; exact hA18
    have hB19 : lcB 19 = some (.int IntTy.u32 0) := by simp [lcB, Locals.upd]
    have hB5 : lcB 5 = some (.int IntTy.u32 nNodes) := by
      rw [show lcB 5 = lcA 5 from by simp [lcB, Locals.upd]]
      show lcA 5 = _; rw [show lcA 5 = lc 5 from by simp [lcA, Locals.upd]]; exact hlc5
    obtain ⟨st1, hLoop14, hMem1, h18_1, hFrame1, hRo1⟩ :=
      indices_loop14_exs (loc := lcB) (m := m) (ro := rr)
        (bp := anbase.b) (bq := anbase.o + i * 120) (blk := anblk)
        (cbase := cbase i) (cblk := cblk i)
        (ins := an.channels.map (fun ch => ch.sampler))
        (outs := an.channels.map (fun ch => ch.targetNode))
        (nSamplers := an.samplers.length) (nNodes := nNodes)
        hB18 hB19 hB5 hanims.hm
        (by have := hanims.hbnd i hilt; omega)
        (by have := hanims.hbnd i hilt; omega)
        (by simpa [an] using hanims.hchptr i hilt)
        (hanims.hchbase i hilt)
        (by simpa [an] using hanims.hchcount i hilt)
        (by simpa [an] using hanims.hchlen32 i hilt)
        (by simpa [an] using hanims.hsamcount i hilt)
        (by simpa [an] using hanims.hsamlen32 i hilt)
        hnnodes32 (by simp) (by simpa [an] using hanims.hchS i hilt)
        (by simpa [an] using hanims.hchT i hilt)
    have hsetPart1 : ExS Gen.prog ⟨lcA, m, rr⟩ part1
        (if an.channels.all (fun ch => GlTF.validIdx ch.sampler an.samplers.length) &&
            an.channels.all (fun ch => GlTF.validOptIdx ch.targetNode nNodes)
         then Outcome.normal else Outcome.ret (some (.int IntTy.i32 0))) st1 := by
      have h := ExS.seq hset19A hLoop14
      simpa [List.all_map, Function.comp_def] using h
    have h0_1 : st1.locals 0 = lc 0 := by
      rw [hFrame1 0 (by decide)]; show lcB 0 = lc 0; simp [lcB, lcA, Locals.upd]
    have h1_1 : st1.locals 1 = lc 1 := by
      rw [hFrame1 1 (by decide)]; show lcB 1 = lc 1; simp [lcB, lcA, Locals.upd]
    have h3_1 : st1.locals 3 = lc 3 := by
      rw [hFrame1 3 (by decide)]; show lcB 3 = lc 3; simp [lcB, lcA, Locals.upd]
    have h5_1 : st1.locals 5 = lc 5 := by
      rw [hFrame1 5 (by decide)]; show lcB 5 = lc 5; simp [lcB, lcA, Locals.upd]
    by_cases hch : (an.channels.all (fun ch => GlTF.validIdx ch.sampler an.samplers.length) &&
        an.channels.all (fun ch => GlTF.validOptIdx ch.targetNode nNodes)) = true
    · have hPart1N : ExS Gen.prog ⟨lcA, m, rr⟩ part1 Outcome.normal st1 := by
        simpa [hch] using hsetPart1
      let lcC := st1.locals.upd 19 (.int IntTy.u32 0)
      have hset19C : ExS Gen.prog st1 set19 Outcome.normal ⟨lcC, m, rr⟩ := by
        have h := ExS.set (p := Gen.prog) (s := st1) (i := 19)
          (EvE.cast (EvE.const (v := .int IntTy.i32 0)) evalCast_u32_i32_zero)
        simpa [set19, lcC, hMem1, hRo1] using h
      have hC18 : lcC 18 = some (.ptr anbase.b (anbase.o + i * 120)) := by
        rw [show lcC 18 = st1.locals 18 from by simp [lcC, Locals.upd]]
        exact h18_1
      have hC19 : lcC 19 = some (.int IntTy.u32 0) := by simp [lcC, Locals.upd]
      have hC3 : lcC 3 = some (.int IntTy.u32 nAcc) := by
        rw [show lcC 3 = st1.locals 3 from by simp [lcC, Locals.upd]]
        rw [h3_1]; exact hlc3
      obtain ⟨st2, hLoop15, hMem2, h18_2, hFrame2, hRo2⟩ :=
        indices_loop15_exs (loc := lcC) (m := m) (ro := rr)
          (bp := anbase.b) (bq := anbase.o + i * 120) (blk := anblk)
          (abase := sbase i) (ablk := sblk i)
          (ins := an.samplers.map (fun s => s.input))
          (outs := an.samplers.map (fun s => s.output)) (nAcc := nAcc)
          hC18 hC19 hC3 hanims.hm
          (by have := hanims.hbnd i hilt; omega)
          (by have := hanims.hbnd i hilt; omega)
          (by simpa [an] using hanims.hsamptr i hilt)
          (hanims.hsambase i hilt)
          (by simpa [an] using hanims.hsamcount i hilt)
          (by simpa [an] using hanims.hsamlen32 i hilt)
          hnacc32 (by simp) (by simpa [an] using hanims.hsamIn i hilt)
          (by simpa [an] using hanims.hsamOut i hilt)
      have hPart2 : ExS Gen.prog st1 part2
          (if an.samplers.all (fun s => GlTF.validIdx s.input nAcc) &&
              an.samplers.all (fun s => GlTF.validIdx s.output nAcc)
           then Outcome.normal else Outcome.ret (some (.int IntTy.i32 0))) st2 := by
        have h := ExS.seq hset19C hLoop15
        simpa [List.all_map, Function.comp_def] using h
      have h0_2 : st2.locals 0 = lc 0 := by
        rw [hFrame2 0 (by decide)]; show lcC 0 = lc 0
        rw [show lcC 0 = st1.locals 0 from by simp [lcC, Locals.upd]]
        exact h0_1
      have h1_2 : st2.locals 1 = lc 1 := by
        rw [hFrame2 1 (by decide)]; show lcC 1 = lc 1
        rw [show lcC 1 = st1.locals 1 from by simp [lcC, Locals.upd]]
        exact h1_1
      have h3_2 : st2.locals 3 = lc 3 := by
        rw [hFrame2 3 (by decide)]; show lcC 3 = lc 3
        rw [show lcC 3 = st1.locals 3 from by simp [lcC, Locals.upd]]
        exact h3_1
      have h5_2 : st2.locals 5 = lc 5 := by
        rw [hFrame2 5 (by decide)]; show lcC 5 = lc 5
        rw [show lcC 5 = st1.locals 5 from by simp [lcC, Locals.upd]]
        exact h5_1
      by_cases hs : (an.samplers.all (fun s => GlTF.validIdx s.input nAcc) &&
          an.samplers.all (fun s => GlTF.validIdx s.output nAcc)) = true
      · have hPart2N : ExS Gen.prog st1 part2 Outcome.normal st2 := by
          simpa [hs] using hPart2
        have hRest := ExS.seq hPart1N hPart2N
        have hwhole := ExS.seq hset18 hRest
        have hvc : an.channels.all (fun ch =>
            GlTF.validIdx ch.sampler an.samplers.length &&
            GlTF.validOptIdx ch.targetNode nNodes) = true := by
          rw [List.all_and]; exact hch
        have hvs : an.samplers.all (fun s =>
            GlTF.validIdx s.input nAcc && GlTF.validIdx s.output nAcc) = true := by
          rw [List.all_and]; exact hs
        have hokT : okAt i = true := by
          simp [okAt, List.getElem?_eq_getElem hilt, an, hvc, hvs]
        exact ⟨st2, by simpa [hokT] using hwhole, hMem2, hRo2, h0_2, h1_2, h3_2, h5_2⟩
      · have hsF := Bool.eq_false_iff.mpr hs
        have hPart2R : ExS Gen.prog st1 part2
            (Outcome.ret (some (.int IntTy.i32 0))) st2 := by
          simpa [hsF] using hPart2
        have hRest := ExS.seq hPart1N hPart2R
        have hwhole := ExS.seq hset18 hRest
        have hvc : an.channels.all (fun ch =>
            GlTF.validIdx ch.sampler an.samplers.length &&
            GlTF.validOptIdx ch.targetNode nNodes) = true := by
          rw [List.all_and]; exact hch
        have hvsF : an.samplers.all (fun s =>
            GlTF.validIdx s.input nAcc && GlTF.validIdx s.output nAcc) = false := by
          rw [List.all_and]; exact hsF
        have hokF : okAt i = false := by
          simp [okAt, List.getElem?_eq_getElem hilt, an, hvc, hvsF]
        exact ⟨st2, by simpa [hokF] using hwhole, hMem2, hRo2, h0_2, h1_2, h3_2, h5_2⟩
    · have hchF := Bool.eq_false_iff.mpr hch
      have hPart1R : ExS Gen.prog ⟨lcA, m, rr⟩ part1
          (Outcome.ret (some (.int IntTy.i32 0))) st1 := by
        simpa [hchF] using hsetPart1
      have hRest : ExS Gen.prog ⟨lcA, m, rr⟩ (.seq part1 part2)
          (Outcome.ret (some (.int IntTy.i32 0))) st1 :=
        ExS.seq_ret hPart1R
      have hwhole := ExS.seq hset18 hRest
      have hvcF : an.channels.all (fun ch =>
          GlTF.validIdx ch.sampler an.samplers.length &&
          GlTF.validOptIdx ch.targetNode nNodes) = false := by
        rw [List.all_and]; exact hchF
      have hokF : okAt i = false := by
        simp [okAt, List.getElem?_eq_getElem hilt, an, hvcF]
      exact ⟨st1, by simpa [hokF] using hwhole, hMem1, hRo1, h0_1, h1_1, h3_1, h5_1⟩
  have hok : ∀ i st, i < mo.animations.length → Inv i st → okAt i = true →
      ∃ stB stS, ExS Gen.prog st body Outcome.normal stB ∧
        ExS Gen.prog stB (incStmt 1) Outcome.normal stS ∧ Inv (i + 1) stS := by
    intro i st hilt hInv hOk
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1, hlc3, hlc5⟩
    dsimp at hmm hlc0 hlc1 hlc3 hlc5
    subst mm
    obtain ⟨stB, hb, hMemB, hRoB, h0B, h1B, h3B, h5B⟩ :=
      hbodyAny i lc rr hilt hlc0 hlc1 hlc3 hlc5
    have hbN : ExS Gen.prog ⟨lc, m, rr⟩ body Outcome.normal stB := by
      simpa [hOk] using hb
    cases stB with
    | mk lcB mmB rrB =>
      dsimp at hMemB hRoB h0B h1B h3B h5B
      subst mmB
      subst rrB
      have h1Bv : lcB 1 = some (.int IntTy.u32 i) := by rw [h1B]; exact hlc1
      have hstep := incStep_exs 1 lcB m rr i (by omega) (by omega) h1Bv
      refine ⟨⟨lcB, m, rr⟩, ⟨lcB.upd 1 (.int IntTy.u32 (i + 1)), m, rr⟩,
        hbN, hstep, ?_⟩
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 0 = some (.ptr mp mq)
        rw [show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 0 = lcB 0 from by simp [Locals.upd]]
        rw [h0B]; exact hlc0
      · simp [Locals.upd]
      · show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 3 = some (.int IntTy.u32 nAcc)
        rw [show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 3 = lcB 3 from by simp [Locals.upd]]
        rw [h3B]; exact hlc3
      · show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 5 = some (.int IntTy.u32 nNodes)
        rw [show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 5 = lcB 5 from by simp [Locals.upd]]
        rw [h5B]; exact hlc5
  have hfail : ∀ i st, i < mo.animations.length → Inv i st → okAt i = false →
      ∃ stF, ExS Gen.prog st body
        (Outcome.ret (some (.int IntTy.i32 0))) stF ∧ Keep stF := by
    intro i st hilt hInv hOkF
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1, hlc3, hlc5⟩
    dsimp at hmm hlc0 hlc1 hlc3 hlc5
    subst mm
    obtain ⟨stB, hb, hMemB, hRoB, h0B, h1B, h3B, h5B⟩ :=
      hbodyAny i lc rr hilt hlc0 hlc1 hlc3 hlc5
    have hbR : ExS Gen.prog ⟨lc, m, rr⟩ body
        (Outcome.ret (some (.int IntTy.i32 0))) stB := by
      simpa [hOkF] using hb
    exact ⟨stB, hbR, hMemB, by rw [h0B]; exact hlc0⟩
  have hkeep : ∀ i st, Inv i st → Keep st := by
    intro i st hInv; exact ⟨hInv.1, hInv.2.1⟩
  have hloop := loop_exs_gen Gen.prog mo.animations.length cond body (incStmt 1)
    okAt Inv Keep hcond hok hfail hkeep 0 ⟨loc, m, ro⟩ (by omega)
    ⟨rfl, h0, h1, h3, h5⟩
  obtain ⟨st', hL, hKeep⟩ := hloop
  have hrange : okRange okAt mo.animations.length 0 =
      mo.animations.all (fun an =>
        an.channels.all (fun ch =>
          GlTF.validIdx ch.sampler an.samplers.length &&
          GlTF.validOptIdx ch.targetNode nNodes) &&
        an.samplers.all (fun s =>
          GlTF.validIdx s.input nAcc && GlTF.validIdx s.output nAcc)) := by
    apply okRange_all
    intro i hi
    simp [okAt, List.getElem?_eq_getElem hi]
  have hloopEq : Gen.tg3__indices_ok_loop16 =
      .loop (.ite cond body .brk) (incStmt 1) := by
    dsimp [cond, body, set18, part1, part2, set19, incStmt]; rfl
  refine ⟨st', ?_, hKeep.1, hKeep.2.trans h0.symm⟩
  rw [hloopEq]
  simpa [hrange] using hL


structure NodeIdxArrayAt (m : Mem) (base : Loc) (blk : Block)
    (nodes : List Node)
    (cbase : Nat → Loc) (cblk : Nat → Block)
    (lbase : Nat → Loc) (lblk : Nat → Block) : Prop where
  hm : m base.b = some blk
  hbnd : ∀ i (hi : i < nodes.length), base.o + i * 376 + 68 ≤ blk.length
  hmesh : ∀ i (hi : i < nodes.length),
    List.take 4 (List.drop (base.o + i * 376 + 24) blk) =
      encodeLE 4 (GlTF.wrap32 nodes[i].mesh)
  hskin : ∀ i (hi : i < nodes.length),
    List.take 4 (List.drop (base.o + i * 376 + 20) blk) =
      encodeLE 4 (GlTF.wrap32 nodes[i].skin)
  hcam : ∀ i (hi : i < nodes.length),
    List.take 4 (List.drop (base.o + i * 376 + 16) blk) =
      encodeLE 4 (GlTF.wrap32 nodes[i].camera)
  hlight : ∀ i (hi : i < nodes.length),
    List.take 4 (List.drop (base.o + i * 376 + 28) blk) =
      encodeLE 4 (GlTF.wrap32 nodes[i].light)
  hemit : ∀ i (hi : i < nodes.length),
    List.take 4 (List.drop (base.o + i * 376 + 32) blk) =
      encodeLE 4 (GlTF.wrap32 nodes[i].emitter)
  hcptr : ∀ i (hi : i < nodes.length),
    0 < nodes[i].children.length → List.take 8 (List.drop (base.o + i * 376 + 56) blk) =
      encodeLE 8 (ptrPack (.ptr (cbase i).b (cbase i).o))
  hcbase : ∀ i (hi : i < nodes.length), (cbase i).Ok
  hccount : ∀ i (hi : i < nodes.length),
    List.take 4 (List.drop (base.o + i * 376 + 64) blk) =
      encodeLE 4 nodes[i].children.length
  hclen32 : ∀ i (hi : i < nodes.length), nodes[i].children.length < 4294967296
  hcarr : ∀ i (hi : i < nodes.length),
    I32FieldArrayAt m (cbase i) (cblk i) 4 0 nodes[i].children
  hlptr : ∀ i (hi : i < nodes.length),
    0 < nodes[i].lods.length → List.take 8 (List.drop (base.o + i * 376 + 40) blk) =
      encodeLE 8 (ptrPack (.ptr (lbase i).b (lbase i).o))
  hlbase : ∀ i (hi : i < nodes.length), (lbase i).Ok
  hlcount : ∀ i (hi : i < nodes.length),
    List.take 4 (List.drop (base.o + i * 376 + 48) blk) =
      encodeLE 4 nodes[i].lods.length
  hllen32 : ∀ i (hi : i < nodes.length), nodes[i].lods.length < 4294967296
  hlarr : ∀ i (hi : i < nodes.length),
    I32FieldArrayAt m (lbase i) (lblk i) 4 0 nodes[i].lods


theorem indices_loop9_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block) (nbase : Loc) (nblk : Block)
    (cbase : Nat → Loc) (cblk : Nat → Block)
    (lbase : Nat → Loc) (lblk : Nat → Block) (mo : Model)
    (nNodes nMesh nSkin nCam nLight nEmit : Nat)
    (h0 : loc 0 = some (.ptr mp mq))
    (h1 : loc 1 = some (.int IntTy.u32 0))
    (h5 : loc 5 = some (.int IntTy.u32 nNodes))
    (hm : m mp = some mblk) (hmblk : mq + 244 ≤ mblk.length)
    (hnptr : 0 < mo.nodes.length → List.take 8 (List.drop (mq + 104) mblk) =
      encodeLE 8 (ptrPack (.ptr nbase.b nbase.o)))
    (hnbase : nbase.Ok)
    (hncount : List.take 4 (List.drop (mq + 112) mblk) =
      encodeLE 4 mo.nodes.length)
    (hn32 : mo.nodes.length < 4294967296)
    (hmeshF : List.take 4 (List.drop (mq + 96) mblk) = encodeLE 4 nMesh)
    (hskinF : List.take 4 (List.drop (mq + 160) mblk) = encodeLE 4 nSkin)
    (hcamF : List.take 4 (List.drop (mq + 192) mblk) = encodeLE 4 nCam)
    (hlightF : List.take 4 (List.drop (mq + 224) mblk) = encodeLE 4 nLight)
    (hemitF : List.take 4 (List.drop (mq + 240) mblk) = encodeLE 4 nEmit)
    (hnodes32 : nNodes < 4294967296)
    (hmesh32 : nMesh < 4294967296) (hskin32 : nSkin < 4294967296)
    (hcam32 : nCam < 4294967296) (hlight32 : nLight < 4294967296)
    (hemit32 : nEmit < 4294967296)
    (hnodes : NodeIdxArrayAt m nbase nblk mo.nodes cbase cblk lbase lblk) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop9
      (if mo.nodes.all (fun nd =>
          GlTF.validOptIdx nd.mesh nMesh &&
          GlTF.validOptIdx nd.skin nSkin &&
          GlTF.validOptIdx nd.camera nCam &&
          GlTF.validOptIdx nd.light nLight &&
          GlTF.validOptIdx nd.emitter nEmit &&
          nd.children.all (fun c => GlTF.validIdx c nNodes) &&
          nd.lods.all (fun c => GlTF.validIdx c nNodes))
       then Outcome.normal else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 0 = loc 0 := by
  let cond : Expr := .bin .lt (some IntTy.u32) (.var 1)
    (.load (.int IntTy.u32) (.field (.var 0) 112))
  let okAt : Nat → Bool := fun i =>
    match mo.nodes[i]? with
    | some nd => GlTF.validOptIdx nd.mesh nMesh &&
        GlTF.validOptIdx nd.skin nSkin &&
        GlTF.validOptIdx nd.camera nCam &&
        GlTF.validOptIdx nd.light nLight &&
        GlTF.validOptIdx nd.emitter nEmit &&
        nd.children.all (fun c => GlTF.validIdx c nNodes) &&
        nd.lods.all (fun c => GlTF.validIdx c nNodes)
    | none => true
  let Inv : Nat → State → Prop := fun i st =>
    st.mem = m ∧ st.locals 0 = some (.ptr mp mq) ∧
      st.locals 1 = some (.int IntTy.u32 i) ∧
      st.locals 5 = some (.int IntTy.u32 nNodes)
  let Keep : State → Prop := fun st =>
    st.mem = m ∧ st.locals 0 = some (.ptr mp mq)
  let fe1 : Expr := .load (.int IntTy.i32) (.field (.var 14) 24)
  let fe2 : Expr := .load (.int IntTy.i32) (.field (.var 14) 20)
  let fe3 : Expr := .load (.int IntTy.i32) (.field (.var 14) 16)
  let fe4 : Expr := .load (.int IntTy.i32) (.field (.var 14) 28)
  let fe5 : Expr := .load (.int IntTy.i32) (.field (.var 14) 32)
  let le1 : Expr := .load (.int IntTy.u32) (.field (.var 0) 96)
  let le2 : Expr := .load (.int IntTy.u32) (.field (.var 0) 160)
  let le3 : Expr := .load (.int IntTy.u32) (.field (.var 0) 192)
  let le4 : Expr := .load (.int IntTy.u32) (.field (.var 0) 224)
  let le5 : Expr := .load (.int IntTy.u32) (.field (.var 0) 240)
  let ite1 : Stmt := .ite (.un .lnot IntTy.i32 (.call 19 [fe1, le1]))
    (.ret (some (.const (.int IntTy.i32 0)))) .skip
  let ite2 : Stmt := .ite (.un .lnot IntTy.i32 (.call 19 [fe2, le2]))
    (.ret (some (.const (.int IntTy.i32 0)))) .skip
  let ite3 : Stmt := .ite (.un .lnot IntTy.i32 (.call 19 [fe3, le3]))
    (.ret (some (.const (.int IntTy.i32 0)))) .skip
  let ite4 : Stmt := .ite (.un .lnot IntTy.i32 (.call 19 [fe4, le4]))
    (.ret (some (.const (.int IntTy.i32 0)))) .skip
  let ite5 : Stmt := .ite (.un .lnot IntTy.i32 (.call 19 [fe5, le5]))
    (.ret (some (.const (.int IntTy.i32 0)))) .skip
  let set14 : Stmt := .set 14 (.index (.load .ptr (.field (.var 0) 104)) (.var 1) 376)
  let set15 : Stmt := .set 15 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))
  let part1 : Stmt := .seq set15 Gen.tg3__indices_ok_loop7
  let part2 : Stmt := .seq set15 Gen.tg3__indices_ok_loop8
  let tail : Stmt := .seq part1 part2
  let r5 : Stmt := .seq ite5 tail
  let r4 : Stmt := .seq ite4 r5
  let r3 : Stmt := .seq ite3 r4
  let r2 : Stmt := .seq ite2 r3
  let r1 : Stmt := .seq ite1 r2
  let body : Stmt := .seq set14 r1
  have hcond : ∀ i st, i ≤ mo.nodes.length → Inv i st →
      EvE Gen.prog st cond (boolVal (decide (i < mo.nodes.length))) := by
    intro i st hle hInv
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1, hlc5⟩
    dsimp at hmm hlc0 hlc1 hlc5
    subst mm
    have hcnt := evFieldU32 lc m rr 0 mp mq mblk hlc0 hm 112
      mo.nodes.length (by omega) hn32 hncount
    exact EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 1) hlc1) hcnt
      (evalBin_lt_u32 i mo.nodes.length (by omega) hn32)
  have hbodyAny : ∀ i lc rr (hilt : i < mo.nodes.length),
      lc 0 = some (.ptr mp mq) → lc 1 = some (.int IntTy.u32 i) →
      lc 5 = some (.int IntTy.u32 nNodes) →
      ∃ stB, ExS Gen.prog ⟨lc, m, rr⟩ body
        (if okAt i then Outcome.normal
         else Outcome.ret (some (.int IntTy.i32 0))) stB ∧
        stB.mem = m ∧ stB.ro = rr ∧ stB.locals 0 = lc 0 ∧
        stB.locals 1 = lc 1 ∧ stB.locals 5 = lc 5 := by
    intro i lc rr hilt hlc0 hlc1 hlc5
    let nd := mo.nodes[i]'hilt
    have hbase := evLoadPtrQ lc m rr 0 mp mq mblk hlc0 hm 104 nbase
      (by omega) hnbase (hnptr (by omega))
    have hidx : EvE Gen.prog ⟨lc, m, rr⟩
        (.index (.load .ptr (.field (.var 0) 104)) (.var 1) 376)
        (.ptr nbase.b (nbase.o + i * 376)) := by
      simpa using evIndexPtrVar lc m rr 1 nbase.b nbase.o i nblk
        (.load .ptr (.field (.var 0) 104)) 376 hbase hlc1
        (by have := hnodes.hbnd i hilt; omega) hnodes.hm
    have hset14 : ExS Gen.prog ⟨lc, m, rr⟩ set14 Outcome.normal
        ⟨lc.upd 14 (.ptr nbase.b (nbase.o + i * 376)), m, rr⟩ :=
      ExS.set (i := 14) (v := .ptr nbase.b (nbase.o + i * 376)) hidx
    let lcA := lc.upd 14 (.ptr nbase.b (nbase.o + i * 376))
    have hA14 : lcA 14 = some (.ptr nbase.b (nbase.o + i * 376)) := by simp [lcA, Locals.upd]
    have hA0 : lcA 0 = lc 0 := by simp [lcA, Locals.upd]
    have hA1 : lcA 1 = lc 1 := by simp [lcA, Locals.upd]
    have hA5 : lcA 5 = lc 5 := by simp [lcA, Locals.upd]
    have hf1 : EvE Gen.prog ⟨lcA, m, rr⟩ fe1
        (.int IntTy.i32 (GlTF.wrap32 nd.mesh)) := by
      have hp := evFieldPtr lcA m rr 14 nbase.b (nbase.o + i * 376) nblk hA14 hnodes.hm
        24 (by have := hnodes.hbnd i hilt; omega)
      have h := evLoadIntAt lcA m rr _ nbase.b (nbase.o + i * 376 + 24) nblk
        IntTy.i32 4 (GlTF.wrap32 nd.mesh) hp rfl hnodes.hm
        (by have := hnodes.hbnd i hilt; omega) (t3_w32 nd.mesh)
        (by simpa [nd] using hnodes.hmesh i hilt)
      simpa [fe1] using h
    have hf2 : EvE Gen.prog ⟨lcA, m, rr⟩ fe2
        (.int IntTy.i32 (GlTF.wrap32 nd.skin)) := by
      have hp := evFieldPtr lcA m rr 14 nbase.b (nbase.o + i * 376) nblk hA14 hnodes.hm
        20 (by have := hnodes.hbnd i hilt; omega)
      have h := evLoadIntAt lcA m rr _ nbase.b (nbase.o + i * 376 + 20) nblk
        IntTy.i32 4 (GlTF.wrap32 nd.skin) hp rfl hnodes.hm
        (by have := hnodes.hbnd i hilt; omega) (t3_w32 nd.skin)
        (by simpa [nd] using hnodes.hskin i hilt)
      simpa [fe2] using h
    have hf3 : EvE Gen.prog ⟨lcA, m, rr⟩ fe3
        (.int IntTy.i32 (GlTF.wrap32 nd.camera)) := by
      have hp := evFieldPtr lcA m rr 14 nbase.b (nbase.o + i * 376) nblk hA14 hnodes.hm
        16 (by have := hnodes.hbnd i hilt; omega)
      have h := evLoadIntAt lcA m rr _ nbase.b (nbase.o + i * 376 + 16) nblk
        IntTy.i32 4 (GlTF.wrap32 nd.camera) hp rfl hnodes.hm
        (by have := hnodes.hbnd i hilt; omega) (t3_w32 nd.camera)
        (by simpa [nd] using hnodes.hcam i hilt)
      simpa [fe3] using h
    have hf4 : EvE Gen.prog ⟨lcA, m, rr⟩ fe4
        (.int IntTy.i32 (GlTF.wrap32 nd.light)) := by
      have hp := evFieldPtr lcA m rr 14 nbase.b (nbase.o + i * 376) nblk hA14 hnodes.hm
        28 (by have := hnodes.hbnd i hilt; omega)
      have h := evLoadIntAt lcA m rr _ nbase.b (nbase.o + i * 376 + 28) nblk
        IntTy.i32 4 (GlTF.wrap32 nd.light) hp rfl hnodes.hm
        (by have := hnodes.hbnd i hilt; omega) (t3_w32 nd.light)
        (by simpa [nd] using hnodes.hlight i hilt)
      simpa [fe4] using h
    have hf5 : EvE Gen.prog ⟨lcA, m, rr⟩ fe5
        (.int IntTy.i32 (GlTF.wrap32 nd.emitter)) := by
      have hp := evFieldPtr lcA m rr 14 nbase.b (nbase.o + i * 376) nblk hA14 hnodes.hm
        32 (by have := hnodes.hbnd i hilt; omega)
      have h := evLoadIntAt lcA m rr _ nbase.b (nbase.o + i * 376 + 32) nblk
        IntTy.i32 4 (GlTF.wrap32 nd.emitter) hp rfl hnodes.hm
        (by have := hnodes.hbnd i hilt; omega) (t3_w32 nd.emitter)
        (by simpa [nd] using hnodes.hemit i hilt)
      simpa [fe5] using h
    have hl1 : EvE Gen.prog ⟨lcA, m, rr⟩ le1 (.int IntTy.u32 nMesh) := by
      have h := evFieldU32 lcA m rr 0 mp mq mblk (by rw [hA0]; exact hlc0) hm 96 nMesh
        (by omega) hmesh32 hmeshF
      simpa [le1] using h
    have hl2 : EvE Gen.prog ⟨lcA, m, rr⟩ le2 (.int IntTy.u32 nSkin) := by
      have h := evFieldU32 lcA m rr 0 mp mq mblk (by rw [hA0]; exact hlc0) hm 160 nSkin
        (by omega) hskin32 hskinF
      simpa [le2] using h
    have hl3 : EvE Gen.prog ⟨lcA, m, rr⟩ le3 (.int IntTy.u32 nCam) := by
      have h := evFieldU32 lcA m rr 0 mp mq mblk (by rw [hA0]; exact hlc0) hm 192 nCam
        (by omega) hcam32 hcamF
      simpa [le3] using h
    have hl4 : EvE Gen.prog ⟨lcA, m, rr⟩ le4 (.int IntTy.u32 nLight) := by
      have h := evFieldU32 lcA m rr 0 mp mq mblk (by rw [hA0]; exact hlc0) hm 224 nLight
        (by omega) hlight32 hlightF
      simpa [le4] using h
    have hl5 : EvE Gen.prog ⟨lcA, m, rr⟩ le5 (.int IntTy.u32 nEmit) := by
      have h := evFieldU32 lcA m rr 0 mp mq mblk (by rw [hA0]; exact hlc0) hm 240 nEmit
        (by omega) hemit32 hemitF
      simpa [le5] using h
    -- sequential check chain
    by_cases hc1 : GlTF.validOptIdx nd.mesh nMesh = true
    · have hs1 := optCheckSkip lcA m rr fe1 le1 nd.mesh nMesh hmesh32 hf1 hl1 hc1
      by_cases hc2 : GlTF.validOptIdx nd.skin nSkin = true
      · have hs2 := optCheckSkip lcA m rr fe2 le2 nd.skin nSkin hskin32 hf2 hl2 hc2
        by_cases hc3 : GlTF.validOptIdx nd.camera nCam = true
        · have hs3 := optCheckSkip lcA m rr fe3 le3 nd.camera nCam hcam32 hf3 hl3 hc3
          by_cases hc4 : GlTF.validOptIdx nd.light nLight = true
          · have hs4 := optCheckSkip lcA m rr fe4 le4 nd.light nLight hlight32 hf4 hl4 hc4
            by_cases hc5 : GlTF.validOptIdx nd.emitter nEmit = true
            · have hs5 := optCheckSkip lcA m rr fe5 le5 nd.emitter nEmit
                hemit32 hf5 hl5 hc5
              have hset15 : ExS Gen.prog ⟨lcA, m, rr⟩ set15 Outcome.normal
                  ⟨lcA.upd 15 (.int IntTy.u32 0), m, rr⟩ :=
                ExS.set (i := 15)
                  (EvE.cast (EvE.const (v := .int IntTy.i32 0)) evalCast_u32_i32_zero)
              let lcB := lcA.upd 15 (.int IntTy.u32 0)
              have hB14 : lcB 14 = some (.ptr nbase.b (nbase.o + i * 376)) := by
                rw [show lcB 14 = lcA 14 from by simp [lcB, Locals.upd]]; exact hA14
              have hB15 : lcB 15 = some (.int IntTy.u32 0) := by simp [lcB, Locals.upd]
              have hB5 : lcB 5 = some (.int IntTy.u32 nNodes) := by
                rw [show lcB 5 = lcA 5 from by simp [lcB, Locals.upd]]
                rw [show lcA 5 = lc 5 from by simp [lcA, Locals.upd]]; exact hlc5
              obtain ⟨st1, hLoop7, hMem1, h14_1, h5_1, hFrame1, hRo1⟩ :=
                indices_loop7_exs (loc := lcB) (m := m) (ro := rr)
                  (bp := nbase.b) (bq := nbase.o + i * 376) (blk := nblk)
                  (abase := cbase i) (ablk := cblk i)
                  (vals := nd.children) (limv := nNodes)
                  hB14 hB15 hB5 hnodes.hm
                  (by have := hnodes.hbnd i hilt; omega)
                  (by have := hnodes.hbnd i hilt; omega)
                  (by simpa [nd] using hnodes.hcptr i hilt)
                  (hnodes.hcbase i hilt)
                  (by simpa [nd] using hnodes.hccount i hilt)
                  (by simpa [nd] using hnodes.hclen32 i hilt)
                  hnodes32 (by simpa [nd] using hnodes.hcarr i hilt)
              have hPart1 : ExS Gen.prog ⟨lcA, m, rr⟩ part1
                  (if nd.children.all (fun c => GlTF.validIdx c nNodes)
                   then Outcome.normal else Outcome.ret (some (.int IntTy.i32 0))) st1 :=
                ExS.seq hset15 hLoop7
              have h0_1 : st1.locals 0 = lc 0 := by
                rw [hFrame1 0 (by decide)]; show lcB 0 = lc 0; simp [lcB, lcA, Locals.upd]
              have h1_1 : st1.locals 1 = lc 1 := by
                rw [hFrame1 1 (by decide)]; show lcB 1 = lc 1; simp [lcB, lcA, Locals.upd]
              have h5_1' : st1.locals 5 = lc 5 := by
                rw [hFrame1 5 (by decide)]; show lcB 5 = lc 5; simp [lcB, lcA, Locals.upd]
              by_cases hch : nd.children.all (fun c => GlTF.validIdx c nNodes) = true
              · have hPart1N : ExS Gen.prog ⟨lcA, m, rr⟩ part1 Outcome.normal st1 := by
                  simpa [hch] using hPart1
                let lcC := st1.locals.upd 15 (.int IntTy.u32 0)
                have hset15C : ExS Gen.prog st1 set15 Outcome.normal ⟨lcC, m, rr⟩ := by
                  have h := ExS.set (p := Gen.prog) (s := st1) (i := 15)
                    (EvE.cast (EvE.const (v := .int IntTy.i32 0)) evalCast_u32_i32_zero)
                  simpa [set15, lcC, hMem1, hRo1] using h
                have hC14 : lcC 14 = some (.ptr nbase.b (nbase.o + i * 376)) := by
                  rw [show lcC 14 = st1.locals 14 from by simp [lcC, Locals.upd]]
                  exact h14_1
                have hC15 : lcC 15 = some (.int IntTy.u32 0) := by simp [lcC, Locals.upd]
                have hC5 : lcC 5 = some (.int IntTy.u32 nNodes) := by
                  rw [show lcC 5 = st1.locals 5 from by simp [lcC, Locals.upd]]
                  rw [h5_1']; exact hlc5
                obtain ⟨st2, hLoop8, hMem2, h14_2, h5_2, hFrame2, hRo2⟩ :=
                  indices_loop8_exs (loc := lcC) (m := m) (ro := rr)
                    (bp := nbase.b) (bq := nbase.o + i * 376) (blk := nblk)
                    (abase := lbase i) (ablk := lblk i)
                    (vals := nd.lods) (limv := nNodes)
                    hC14 hC15 hC5 hnodes.hm
                    (by have := hnodes.hbnd i hilt; omega)
                    (by have := hnodes.hbnd i hilt; omega)
                    (by simpa [nd] using hnodes.hlptr i hilt)
                    (hnodes.hlbase i hilt)
                    (by simpa [nd] using hnodes.hlcount i hilt)
                    (by simpa [nd] using hnodes.hllen32 i hilt)
                    hnodes32 (by simpa [nd] using hnodes.hlarr i hilt)
                have hPart2 : ExS Gen.prog st1 part2
                    (if nd.lods.all (fun c => GlTF.validIdx c nNodes)
                     then Outcome.normal else Outcome.ret (some (.int IntTy.i32 0))) st2 :=
                  ExS.seq hset15C hLoop8
                have h0_2 : st2.locals 0 = lc 0 := by
                  rw [hFrame2 0 (by decide)]; show lcC 0 = lc 0
                  rw [show lcC 0 = st1.locals 0 from by simp [lcC, Locals.upd]]
                  exact h0_1
                have h1_2 : st2.locals 1 = lc 1 := by
                  rw [hFrame2 1 (by decide)]; show lcC 1 = lc 1
                  rw [show lcC 1 = st1.locals 1 from by simp [lcC, Locals.upd]]
                  exact h1_1
                have h5_2' : st2.locals 5 = lc 5 := by
                  rw [hFrame2 5 (by decide)]; show lcC 5 = lc 5
                  rw [show lcC 5 = st1.locals 5 from by simp [lcC, Locals.upd]]
                  exact h5_1'
                by_cases hl : nd.lods.all (fun c => GlTF.validIdx c nNodes) = true
                · have hPart2N : ExS Gen.prog st1 part2 Outcome.normal st2 := by
                    simpa [hl] using hPart2
                  have hR5 := ExS.seq hs5 (ExS.seq hPart1N hPart2N)
                  have hR4 := ExS.seq hs4 hR5
                  have hR3 := ExS.seq hs3 hR4
                  have hR2 := ExS.seq hs2 hR3
                  have hR1 := ExS.seq hs1 hR2
                  have hwhole := ExS.seq hset14 hR1
                  have hokT : okAt i = true := by
                    simp [okAt, List.getElem?_eq_getElem hilt, nd, hc1, hc2, hc3, hc4,
                      hc5, hch, hl]
                  exact ⟨st2, by simpa [hokT] using hwhole, hMem2, hRo2, h0_2, h1_2, h5_2'⟩
                · have hlF := Bool.eq_false_iff.mpr hl
                  have hPart2R : ExS Gen.prog st1 part2
                      (Outcome.ret (some (.int IntTy.i32 0))) st2 := by
                    simpa [hlF] using hPart2
                  have hR5 := ExS.seq hs5 (ExS.seq hPart1N hPart2R)
                  have hR4 := ExS.seq hs4 hR5
                  have hR3 := ExS.seq hs3 hR4
                  have hR2 := ExS.seq hs2 hR3
                  have hR1 := ExS.seq hs1 hR2
                  have hwhole := ExS.seq hset14 hR1
                  have hokF : okAt i = false := by
                    simp [okAt, List.getElem?_eq_getElem hilt, nd, hc1, hc2, hc3, hc4,
                      hc5, hch, hlF]
                  exact ⟨st2, by simpa [hokF] using hwhole, hMem2, hRo2, h0_2, h1_2, h5_2'⟩
              · have hchF := Bool.eq_false_iff.mpr hch
                have hPart1R : ExS Gen.prog ⟨lcA, m, rr⟩ part1
                    (Outcome.ret (some (.int IntTy.i32 0))) st1 := by
                  simpa [hchF] using hPart1
                have htailR : ExS Gen.prog ⟨lcA, m, rr⟩ tail
                    (Outcome.ret (some (.int IntTy.i32 0))) st1 :=
                  ExS.seq_ret hPart1R
                have hR5 : ExS Gen.prog ⟨lcA, m, rr⟩ r5
                    (Outcome.ret (some (.int IntTy.i32 0))) st1 :=
                  ExS.seq hs5 htailR
                have hR4 := ExS.seq hs4 hR5
                have hR3 := ExS.seq hs3 hR4
                have hR2 := ExS.seq hs2 hR3
                have hR1 := ExS.seq hs1 hR2
                have hwhole := ExS.seq hset14 hR1
                have hokF : okAt i = false := by
                  simp [okAt, List.getElem?_eq_getElem hilt, nd, hc1, hc2, hc3, hc4,
                    hc5, hchF]
                exact ⟨st1, by simpa [hokF] using hwhole, hMem1, hRo1, h0_1, h1_1, h5_1'⟩
            · have hc5F := Bool.eq_false_iff.mpr hc5
              have hd5 := optCheckRet lcA m rr fe5 le5 nd.emitter nEmit
                hemit32 hf5 hl5 hc5F
              have hR5 : ExS Gen.prog ⟨lcA, m, rr⟩ r5
                  (Outcome.ret (some (.int IntTy.i32 0))) ⟨lcA, m, rr⟩ :=
                ExS.seq_ret hd5
              have hR4 := ExS.seq hs4 hR5
              have hR3 := ExS.seq hs3 hR4
              have hR2 := ExS.seq hs2 hR3
              have hR1 := ExS.seq hs1 hR2
              have hwhole := ExS.seq hset14 hR1
              have hokF : okAt i = false := by
                simp [okAt, List.getElem?_eq_getElem hilt, nd, hc1, hc2, hc3, hc4, hc5F]
              exact ⟨⟨lcA, m, rr⟩, by simpa [hokF] using hwhole, rfl, rfl, hA0, hA1, hA5⟩
          · have hc4F := Bool.eq_false_iff.mpr hc4
            have hd4 := optCheckRet lcA m rr fe4 le4 nd.light nLight
              hlight32 hf4 hl4 hc4F
            have hR4 : ExS Gen.prog ⟨lcA, m, rr⟩ r4
                (Outcome.ret (some (.int IntTy.i32 0))) ⟨lcA, m, rr⟩ :=
              ExS.seq_ret hd4
            have hR3 := ExS.seq hs3 hR4
            have hR2 := ExS.seq hs2 hR3
            have hR1 := ExS.seq hs1 hR2
            have hwhole := ExS.seq hset14 hR1
            have hokF : okAt i = false := by
              simp [okAt, List.getElem?_eq_getElem hilt, nd, hc1, hc2, hc3, hc4F]
            exact ⟨⟨lcA, m, rr⟩, by simpa [hokF] using hwhole, rfl, rfl, hA0, hA1, hA5⟩
        · have hc3F := Bool.eq_false_iff.mpr hc3
          have hd3 := optCheckRet lcA m rr fe3 le3 nd.camera nCam
            hcam32 hf3 hl3 hc3F
          have hR3 : ExS Gen.prog ⟨lcA, m, rr⟩ r3
              (Outcome.ret (some (.int IntTy.i32 0))) ⟨lcA, m, rr⟩ :=
            ExS.seq_ret hd3
          have hR2 := ExS.seq hs2 hR3
          have hR1 := ExS.seq hs1 hR2
          have hwhole := ExS.seq hset14 hR1
          have hokF : okAt i = false := by
            simp [okAt, List.getElem?_eq_getElem hilt, nd, hc1, hc2, hc3F]
          exact ⟨⟨lcA, m, rr⟩, by simpa [hokF] using hwhole, rfl, rfl, hA0, hA1, hA5⟩
      · have hc2F := Bool.eq_false_iff.mpr hc2
        have hd2 := optCheckRet lcA m rr fe2 le2 nd.skin nSkin
          hskin32 hf2 hl2 hc2F
        have hR2 : ExS Gen.prog ⟨lcA, m, rr⟩ r2
            (Outcome.ret (some (.int IntTy.i32 0))) ⟨lcA, m, rr⟩ :=
          ExS.seq_ret hd2
        have hR1 := ExS.seq hs1 hR2
        have hwhole := ExS.seq hset14 hR1
        have hokF : okAt i = false := by
          simp [okAt, List.getElem?_eq_getElem hilt, nd, hc1, hc2F]
        exact ⟨⟨lcA, m, rr⟩, by simpa [hokF] using hwhole, rfl, rfl, hA0, hA1, hA5⟩
    · have hc1F := Bool.eq_false_iff.mpr hc1
      have hd1 := optCheckRet lcA m rr fe1 le1 nd.mesh nMesh hmesh32 hf1 hl1 hc1F
      have hR1 : ExS Gen.prog ⟨lcA, m, rr⟩ r1
          (Outcome.ret (some (.int IntTy.i32 0))) ⟨lcA, m, rr⟩ :=
        ExS.seq_ret hd1
      have hwhole := ExS.seq hset14 hR1
      have hokF : okAt i = false := by
        simp [okAt, List.getElem?_eq_getElem hilt, nd, hc1F]
      exact ⟨⟨lcA, m, rr⟩, by simpa [hokF] using hwhole, rfl, rfl, hA0, hA1, hA5⟩
  have hok : ∀ i st, i < mo.nodes.length → Inv i st → okAt i = true →
      ∃ stB stS, ExS Gen.prog st body Outcome.normal stB ∧
        ExS Gen.prog stB (incStmt 1) Outcome.normal stS ∧ Inv (i + 1) stS := by
    intro i st hilt hInv hOk
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1, hlc5⟩
    dsimp at hmm hlc0 hlc1 hlc5
    subst mm
    obtain ⟨stB, hb, hMemB, hRoB, h0B, h1B, h5B⟩ :=
      hbodyAny i lc rr hilt hlc0 hlc1 hlc5
    have hbN : ExS Gen.prog ⟨lc, m, rr⟩ body Outcome.normal stB := by
      simpa [hOk] using hb
    cases stB with
    | mk lcB mmB rrB =>
      dsimp at hMemB hRoB h0B h1B h5B
      subst mmB
      subst rrB
      have h1Bv : lcB 1 = some (.int IntTy.u32 i) := by rw [h1B]; exact hlc1
      have hstep := incStep_exs 1 lcB m rr i (by omega) (by omega) h1Bv
      refine ⟨⟨lcB, m, rr⟩, ⟨lcB.upd 1 (.int IntTy.u32 (i + 1)), m, rr⟩,
        hbN, hstep, ?_⟩
      refine ⟨rfl, ?_, ?_, ?_⟩
      · show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 0 = some (.ptr mp mq)
        rw [show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 0 = lcB 0 from by simp [Locals.upd]]
        rw [h0B]; exact hlc0
      · simp [Locals.upd]
      · show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 5 = some (.int IntTy.u32 nNodes)
        rw [show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 5 = lcB 5 from by simp [Locals.upd]]
        rw [h5B]; exact hlc5
  have hfail : ∀ i st, i < mo.nodes.length → Inv i st → okAt i = false →
      ∃ stF, ExS Gen.prog st body
        (Outcome.ret (some (.int IntTy.i32 0))) stF ∧ Keep stF := by
    intro i st hilt hInv hOkF
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, hlc0, hlc1, hlc5⟩
    dsimp at hmm hlc0 hlc1 hlc5
    subst mm
    obtain ⟨stB, hb, hMemB, hRoB, h0B, h1B, h5B⟩ :=
      hbodyAny i lc rr hilt hlc0 hlc1 hlc5
    have hbR : ExS Gen.prog ⟨lc, m, rr⟩ body
        (Outcome.ret (some (.int IntTy.i32 0))) stB := by
      simpa [hOkF] using hb
    exact ⟨stB, hbR, hMemB, by rw [h0B]; exact hlc0⟩
  have hkeep : ∀ i st, Inv i st → Keep st := by
    intro i st hInv; exact ⟨hInv.1, hInv.2.1⟩
  have hloop := loop_exs_gen Gen.prog mo.nodes.length cond body (incStmt 1)
    okAt Inv Keep hcond hok hfail hkeep 0 ⟨loc, m, ro⟩ (by omega)
    ⟨rfl, h0, h1, h5⟩
  obtain ⟨st', hL, hKeep⟩ := hloop
  have hrange : okRange okAt mo.nodes.length 0 =
      mo.nodes.all (fun nd =>
        GlTF.validOptIdx nd.mesh nMesh &&
        GlTF.validOptIdx nd.skin nSkin &&
        GlTF.validOptIdx nd.camera nCam &&
        GlTF.validOptIdx nd.light nLight &&
        GlTF.validOptIdx nd.emitter nEmit &&
        nd.children.all (fun c => GlTF.validIdx c nNodes) &&
        nd.lods.all (fun c => GlTF.validIdx c nNodes)) := by
    apply okRange_all
    intro i hi
    simp [okAt, List.getElem?_eq_getElem hi]
  have hloopEq : Gen.tg3__indices_ok_loop9 =
      .loop (.ite cond body .brk) (incStmt 1) := by
    dsimp [cond, body, set14, r1, r2, r3, r4, r5, tail, part1, part2, set15,
      ite1, ite2, ite3, ite4, ite5, fe1, fe2, fe3, fe4, fe5, le1, le2, le3,
      le4, le5, incStmt]; rfl
  refine ⟨st', ?_, hKeep.1, hKeep.2.trans h0.symm⟩
  rw [hloopEq]
  simpa [hrange] using hL


theorem evLoadPtrIndex (loc : Locals) (m : Mem) (ro : Bool)
    (base : Expr) (bf bq stride off j : Nat) (pb : Loc) (blk : Block)
    (hb : EvE Gen.prog ⟨loc, m, ro⟩ base (.ptr bf bq))
    (hj : loc j = some (.int IntTy.u32 off))
    (hm : m bf = some blk)
    (hbnd : bq + off * stride + 8 ≤ blk.length)
    (hpb : pb.Ok)
    (he : List.take 8 (List.drop (bq + off * stride) blk) =
      encodeLE 8 (ptrPack (.ptr pb.b pb.o))) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.load .ptr (.index base (.var j) stride)) (.ptr pb.b pb.o) := by
  have hidx := evIndexPtrVar loc m ro j bf bq off blk base stride hb hj
    (by omega) hm
  have hpval : ptrPack (.ptr pb.b pb.o) < 256 ^ 8 := Loc.pack_lt hpb
  have hload : load m .ptr (.ptr bf (bq + off * stride)) = .ok (.ptr pb.b pb.o) := by
    have h := load_ptr_of_block m bf blk (bq + off * stride)
      (ptrPack (.ptr pb.b pb.o)) hm (by omega) hpval he
    rw [ptrUnpack_pack pb.b pb.o hpb.1 (by have := hpb.2; omega)] at h
    exact h
  exact EvE.load hidx hload

theorem indices_loop3_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (pb po : Nat) (pblk : Block)
    (tbase : Loc) (tblk : Block)
    (tp : Loc) (tpblk : Block)
    (vals : List Int32) (ti tcount nAcc : Nat)
    (h9 : loc 9 = some (.ptr pb po))
    (h11 : loc 11 = some (.int IntTy.u32 ti))
    (h12 : loc 12 = some (.int IntTy.u32 tcount))
    (h13 : loc 13 = some (.int IntTy.u32 0))
    (h3 : loc 3 = some (.int IntTy.u32 nAcc))
    (hm : m pb = some pblk) (hbnd : po + 32 ≤ pblk.length)
    (hptr : List.take 8 (List.drop (po + 24) pblk) =
      encodeLE 8 (ptrPack (.ptr tbase.b tbase.o)))
    (htbase : tbase.Ok)
    (htblk : m tbase.b = some tblk)
    (htbnd : tbase.o + ti * 8 + 8 ≤ tblk.length)
    (htp : List.take 8 (List.drop (tbase.o + ti * 8) tblk) =
      encodeLE 8 (ptrPack (.ptr tp.b tp.o)))
    (htpbase : tp.Ok)
    (htpblk : m tp.b = some tpblk)
    (harrm : I32FieldArrayAt m tp tpblk 24 16 vals)
    (hlen : vals.length = tcount)
    (hcnt32 : tcount < 4294967296)
    (hnacc32 : nAcc < 4294967296) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop3
      (if vals.all (fun v => GlTF.validIdx v nAcc) then Outcome.normal
       else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 9 = some (.ptr pb po) ∧
      (∀ j, j ≠ 13 → st'.locals j = loc j) ∧ st'.ro = ro := by
  let cond : Expr := .bin .lt (some IntTy.u32) (.var 13) (.var 12)
  let baseE : Expr := .load .ptr (.index (.load .ptr (.field (.var 9) 24)) (.var 11) 8)
  let valE : Expr := .load (.int IntTy.i32) (.field (.index baseE (.var 13) 24) 16)
  let limE : Expr := .var 3
  let body : Stmt := .ite (.un .lnot IntTy.i32 (.call 18 [valE, limE]))
    (.ret (some (.const (.int IntTy.i32 0)))) .skip
  let okAt : Nat → Bool := fun i =>
    match vals[i]? with
    | some v => GlTF.validIdx v nAcc
    | none => true
  let Inv : Nat → State → Prop := fun i st =>
    st.mem = m ∧ st.locals 9 = some (.ptr pb po) ∧
      st.locals 11 = some (.int IntTy.u32 ti) ∧
      st.locals 12 = some (.int IntTy.u32 tcount) ∧
      st.locals 13 = some (.int IntTy.u32 i) ∧
      st.locals 3 = some (.int IntTy.u32 nAcc) ∧
      (∀ j, j ≠ 13 → st.locals j = loc j) ∧ st.ro = ro
  let Keep : State → Prop := fun st =>
    st.mem = m ∧ st.locals 9 = some (.ptr pb po) ∧
      (∀ j, j ≠ 13 → st.locals j = loc j) ∧ st.ro = ro
  have hcond : ∀ i st, i ≤ vals.length → Inv i st →
      EvE Gen.prog st cond (boolVal (decide (i < vals.length))) := by
    intro i st hile hInv
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, h9s, h11s, h12s, h13s, h3s, hfr, hro⟩
    dsimp at hmm h9s h11s h12s h13s h3s hro
    subst mm
    have hi32 : i < 4294967296 := by omega
    have hcnt : EvE Gen.prog ⟨lc, m, rr⟩ (.var 12)
        (.int IntTy.u32 tcount) :=
      EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 12) h12s
    have hlt := evalBin_lt_u32 i tcount hi32 hcnt32
    have hdec : decide (i < vals.length) = decide (i < tcount) := by rw [hlen]
    refine EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 13) h13s)
      hcnt ?_
    rw [hdec]
    exact hlt
  have hvalAt : ∀ (lc : Locals) (rr : Bool) i (hi : i < vals.length),
      lc 9 = some (.ptr pb po) → lc 11 = some (.int IntTy.u32 ti) →
      lc 13 = some (.int IntTy.u32 i) →
      EvE Gen.prog ⟨lc, m, rr⟩ valE
        (.int IntTy.i32 (GlTF.wrap32 (vals[i]'hi))) := by
    intro lc rr i hi h9s h11s h13s
    have hbasePtr := evLoadPtrQ lc m rr 9 pb po pblk h9s hm 24 tbase
      (by omega) htbase hptr
    have hbase : EvE Gen.prog ⟨lc, m, rr⟩ baseE (.ptr tp.b tp.o) := by
      have h := evLoadPtrIndex lc m rr (.load .ptr (.field (.var 9) 24))
        tbase.b tbase.o 8 ti 11 tp tblk hbasePtr h11s htblk (by omega) htpbase
        (by simpa using htp)
      simpa [baseE] using h
    exact evLoadI32IndexField lc m rr baseE tp.b tp.o 24 16 i 13
      (GlTF.wrap32 (vals[i]'hi)) tpblk hbase h13s harrm.hm
      (by have := harrm.hbnd i hi; omega) (t3_w32 (vals[i]'hi))
      (by simpa using harrm.hval i hi)
  have hlimEv : ∀ (lc : Locals) (rr : Bool),
      lc 3 = some (.int IntTy.u32 nAcc) →
      EvE Gen.prog ⟨lc, m, rr⟩ limE (.int IntTy.u32 nAcc) := by
    intro lc rr h3s
    exact EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 3) h3s
  have hok : ∀ i st, i < vals.length → Inv i st → okAt i = true →
      ∃ stB stS, ExS Gen.prog st body Outcome.normal stB ∧
        ExS Gen.prog stB (incStmt 13) Outcome.normal stS ∧ Inv (i + 1) stS := by
    intro i st hilt hInv hOk
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, h9s, h11s, h12s, h13s, h3s, hfr, hro⟩
    dsimp at hmm h9s h11s h12s h13s h3s hro
    subst mm
    have hokV : GlTF.validIdx (vals[i]'hilt) nAcc = true := by
      simpa [okAt, List.getElem?_eq_getElem hilt] using hOk
    have hv := hvalAt lc rr i hilt h9s h11s h13s
    have hl := hlimEv lc rr h3s
    have hcall := evCallIdxOk lc m rr valE limE (vals[i]'hilt) nAcc
      hnacc32 hv hl
    have hlnot := evLnotBool lc m rr _ _ (by simpa [boolVal] using hcall)
    have htr : truthy (boolVal (!(GlTF.validIdx (vals[i]'hilt) nAcc))) = .ok false := by
      simp [truthy_boolVal, hokV]
    have hite : ExS Gen.prog ⟨lc, m, rr⟩ body Outcome.normal ⟨lc, m, rr⟩ :=
      ExS.ite (a := _) (b := .skip) (bc := false) hlnot htr ExS.skip
    have hstep := incStep_exs 13 lc m rr i (by omega) (by omega) h13s
    refine ⟨⟨lc, m, rr⟩, ⟨lc.upd 13 (.int IntTy.u32 (i + 1)), m, rr⟩,
      hite, hstep, ?_⟩
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, hro⟩
    · show (lc.upd 13 (.int IntTy.u32 (i + 1))) 9 = some (.ptr pb po)
      rw [show (lc.upd 13 (.int IntTy.u32 (i + 1))) 9 = lc 9 from by simp [Locals.upd]]
      exact h9s
    · show (lc.upd 13 (.int IntTy.u32 (i + 1))) 11 = some (.int IntTy.u32 ti)
      rw [show (lc.upd 13 (.int IntTy.u32 (i + 1))) 11 = lc 11 from by simp [Locals.upd]]
      exact h11s
    · show (lc.upd 13 (.int IntTy.u32 (i + 1))) 12 = some (.int IntTy.u32 tcount)
      rw [show (lc.upd 13 (.int IntTy.u32 (i + 1))) 12 = lc 12 from by simp [Locals.upd]]
      exact h12s
    · simp [Locals.upd]
    · show (lc.upd 13 (.int IntTy.u32 (i + 1))) 3 = some (.int IntTy.u32 nAcc)
      rw [show (lc.upd 13 (.int IntTy.u32 (i + 1))) 3 = lc 3 from by simp [Locals.upd]]
      exact h3s
    · intro j hj
      show (lc.upd 13 (.int IntTy.u32 (i + 1))) j = loc j
      rw [show (lc.upd 13 (.int IntTy.u32 (i + 1))) j = lc j from by
        simp [Locals.upd, hj]]
      exact hfr j hj
  have hfail : ∀ i st, i < vals.length → Inv i st → okAt i = false →
      ∃ stF, ExS Gen.prog st body
        (Outcome.ret (some (.int IntTy.i32 0))) stF ∧ Keep stF := by
    intro i st hilt hInv hOkF
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, h9s, h11s, h12s, h13s, h3s, hfr, hro⟩
    dsimp at hmm h9s h11s h12s h13s h3s hro
    subst mm
    have hokF : GlTF.validIdx (vals[i]'hilt) nAcc = false := by
      simpa [okAt, List.getElem?_eq_getElem hilt] using hOkF
    have hv := hvalAt lc rr i hilt h9s h11s h13s
    have hl := hlimEv lc rr h3s
    have hcall := evCallIdxOk lc m rr valE limE (vals[i]'hilt) nAcc
      hnacc32 hv hl
    have hlnot := evLnotBool lc m rr _ _ (by simpa [boolVal] using hcall)
    have htr : truthy (boolVal (!(GlTF.validIdx (vals[i]'hilt) nAcc))) = .ok true := by
      simp [truthy_boolVal, hokF]
    have hite : ExS Gen.prog ⟨lc, m, rr⟩ body
        (Outcome.ret (some (.int IntTy.i32 0))) ⟨lc, m, rr⟩ :=
      ExS.ite (a := _) (b := .skip) (bc := true) hlnot htr
        (ExS.ret (EvE.const (v := .int IntTy.i32 0)))
    exact ⟨⟨lc, m, rr⟩, hite, rfl, h9s, hfr, hro⟩
  have hkeep : ∀ i st, Inv i st → Keep st := by
    intro i st hInv; exact ⟨hInv.1, hInv.2.1, hInv.2.2.2.2.2.2.1, hInv.2.2.2.2.2.2.2⟩
  have hloop := loop_exs_gen Gen.prog vals.length cond body (incStmt 13)
    okAt Inv Keep hcond hok hfail hkeep 0 ⟨loc, m, ro⟩ (by omega)
    ⟨rfl, h9, h11, h12, h13, h3, fun j hj => by show loc j = loc j; rfl, rfl⟩
  obtain ⟨st', hL, hKeep⟩ := hloop
  have hrange : okRange okAt vals.length 0 =
      vals.all (fun v => GlTF.validIdx v nAcc) := by
    apply okRange_all
    intro i hi
    simp [okAt, List.getElem?_eq_getElem hi]
  refine ⟨st', ?_, hKeep.1, hKeep.2.1, hKeep.2.2.1, hKeep.2.2.2⟩
  have hloopEq : Gen.tg3__indices_ok_loop3 =
      .loop (.ite cond body .brk) (incStmt 13) := by
    dsimp [cond, body, valE, baseE, limE, incStmt]; rfl
  rw [hloopEq]
  simpa [hrange] using hL

structure U32ArrayAt (m : Mem) (base : Loc) (blk : Block)
    (stride foff : Nat) (vals : List Nat) : Prop where
  hm : m base.b = some blk
  hbnd : ∀ i (hi : i < vals.length), base.o + i * stride + foff + 4 ≤ blk.length
  hval : ∀ i (hi : i < vals.length),
    List.take 4 (List.drop (base.o + i * stride + foff) blk) =
      encodeLE 4 (vals[i]'hi)

theorem indices_loop4_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (pb po : Nat) (pblk : Block)
    (tbase : Loc) (tblk : Block)
    (cbase : Loc) (cblk : Block)
    (tpbase : Nat → Loc) (tpblk : Nat → Block)
    (vals : List (List Int32)) (nAcc : Nat)
    (h9 : loc 9 = some (.ptr pb po))
    (h11 : loc 11 = some (.int IntTy.u32 0))
    (h3 : loc 3 = some (.int IntTy.u32 nAcc))
    (hm : m pb = some pblk) (hbnd : po + 44 ≤ pblk.length)
    (htptr : 0 < vals.length → List.take 8 (List.drop (po + 24) pblk) =
      encodeLE 8 (ptrPack (.ptr tbase.b tbase.o)))
    (hcptr : 0 < vals.length → List.take 8 (List.drop (po + 32) pblk) =
      encodeLE 8 (ptrPack (.ptr cbase.b cbase.o)))
    (htcount : List.take 4 (List.drop (po + 40) pblk) =
      encodeLE 4 vals.length)
    (htbase : tbase.Ok)
    (htblk : m tbase.b = some tblk)
    (htbnd : ∀ i (hi : i < vals.length), tbase.o + i * 8 + 8 ≤ tblk.length)
    (htpbase : ∀ i (hi : i < vals.length), (tpbase i).Ok)
    (htp : ∀ i (hi : i < vals.length),
      List.take 8 (List.drop (tbase.o + i * 8) tblk) =
        encodeLE 8 (ptrPack (.ptr (tpbase i).b (tpbase i).o)))
    (htarrm : ∀ i (hi : i < vals.length),
      I32FieldArrayAt m (tpbase i) (tpblk i) 24 16 vals[i])
    (hcbase : cbase.Ok)
    (hcblk : m cbase.b = some cblk)
    (hcounts : U32ArrayAt m cbase cblk 4 0 (vals.map List.length))
    (hlens32 : ∀ i (hi : i < vals.length), (vals[i]'hi).length < 4294967296)
    (hcnt32 : vals.length < 4294967296)
    (hnacc32 : nAcc < 4294967296) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop4
      (if vals.all (fun vs => vs.all (fun v => GlTF.validIdx v nAcc))
       then Outcome.normal else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 9 = some (.ptr pb po) ∧
      st'.locals 3 = some (.int IntTy.u32 nAcc) ∧
      (∀ j, j ≠ 11 → j ≠ 12 → j ≠ 13 → st'.locals j = loc j) ∧
      st'.ro = ro := by
  let cond : Expr := .bin .lt (some IntTy.u32) (.var 11)
    (.load (.int IntTy.u32) (.field (.var 9) 40))
  let tExpr : Expr := .load .ptr (.field (.var 9) 24)
  let cExpr : Expr := .load .ptr (.field (.var 9) 32)
  let tptrExpr : Expr := .load .ptr (.index tExpr (.var 11) 8)
  let countExpr : Expr := .cond cExpr
    (.load (.int IntTy.u32) (.index cExpr (.var 11) 4))
    (.cast IntTy.u32 (.const (.int IntTy.i32 0)))
  let set12 : Stmt := .set 12 countExpr
  let set13 : Stmt := .set 13 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))
  let part3 : Stmt := .seq set13 Gen.tg3__indices_ok_loop3
  let ite1 : Stmt := .ite (.un .lnot IntTy.i32 tExpr) .cont .skip
  let ite2 : Stmt := .ite (.un .lnot IntTy.i32 tptrExpr) .cont .skip
  let body : Stmt := .seq ite1 (.seq ite2 (.seq set12 part3))
  let okAt : Nat → Bool := fun i =>
    match vals[i]? with
    | some vs => vs.all (fun v => GlTF.validIdx v nAcc)
    | none => true
  let Inv : Nat → State → Prop := fun i st =>
    st.mem = m ∧ st.locals 9 = some (.ptr pb po) ∧
      st.locals 11 = some (.int IntTy.u32 i) ∧
      st.locals 3 = some (.int IntTy.u32 nAcc) ∧
      (∀ j, j ≠ 11 → j ≠ 12 → j ≠ 13 → st.locals j = loc j) ∧ st.ro = ro
  let Keep : State → Prop := fun st =>
    st.mem = m ∧ st.locals 9 = some (.ptr pb po) ∧
      st.locals 3 = some (.int IntTy.u32 nAcc) ∧
      (∀ j, j ≠ 11 → j ≠ 12 → j ≠ 13 → st.locals j = loc j) ∧ st.ro = ro
  have hcond : ∀ i st, i ≤ vals.length → Inv i st →
      EvE Gen.prog st cond (boolVal (decide (i < vals.length))) := by
    intro i st hile hInv
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, h9s, h11s, h3s, hfr, hro⟩
    dsimp at hmm h9s h11s h3s hfr hro
    subst mm
    have hcnt := evFieldU32 lc m rr 9 pb po pblk h9s hm 40 vals.length
      (by omega) hcnt32 htcount
    exact EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 11) h11s) hcnt
      (evalBin_lt_u32 i vals.length (by omega) hcnt32)
  have hbodyAny : ∀ i lc rr (hilt : i < vals.length),
      lc 9 = some (.ptr pb po) → lc 11 = some (.int IntTy.u32 i) →
      lc 3 = some (.int IntTy.u32 nAcc) →
      ∃ stB, ExS Gen.prog ⟨lc, m, rr⟩ body
        (if okAt i then Outcome.normal
         else Outcome.ret (some (.int IntTy.i32 0))) stB ∧
        stB.mem = m ∧ stB.ro = rr ∧ stB.locals 9 = lc 9 ∧
        stB.locals 11 = lc 11 ∧ stB.locals 3 = lc 3 ∧
        (∀ j, j ≠ 11 → j ≠ 12 → j ≠ 13 → stB.locals j = lc j) := by
    intro i lc rr hilt h9s h11s h3s
    have htpE := evLoadPtrQ lc m rr 9 pb po pblk h9s hm 24 tbase
      (by omega) htbase (htptr (by omega))
    have hfalse1 : truthy (boolVal (!(true))) = .ok false := by
      simp [truthy_boolVal]
    have hlnot1 : EvE Gen.prog ⟨lc, m, rr⟩
        (.un .lnot IntTy.i32 (.load .ptr (.field (.var 9) 24)))
        (boolVal (!(true))) := by
      refine EvE.un htpE ?_
      simp [evalUn, truthy]
    have hite1 : ExS Gen.prog ⟨lc, m, rr⟩ ite1 Outcome.normal ⟨lc, m, rr⟩ := by
      refine ExS.ite (a := .cont) (b := .skip) (bc := false) hlnot1 ?_ ExS.skip
      simpa [boolVal, truthy_boolVal] using hfalse1
    have htpPtr : EvE Gen.prog ⟨lc, m, rr⟩ tptrExpr (.ptr (tpbase i).b (tpbase i).o) := by
      have h := evLoadPtrIndex lc m rr tExpr tbase.b tbase.o 8 i 11 (tpbase i) tblk htpE h11s htblk
        (by have := htbnd i hilt; omega) (htpbase i hilt)
        (by simpa using htp i hilt)
      simpa [tptrExpr] using h
    have hlnot2 : EvE Gen.prog ⟨lc, m, rr⟩
        (.un .lnot IntTy.i32 tptrExpr) (boolVal (!(true))) := by
      refine EvE.un htpPtr ?_
      simp [evalUn, truthy]
    have hite2 : ExS Gen.prog ⟨lc, m, rr⟩ ite2 Outcome.normal ⟨lc, m, rr⟩ := by
      refine ExS.ite (a := .cont) (b := .skip) (bc := false) hlnot2 ?_ ExS.skip
      simpa [boolVal, truthy_boolVal] using hfalse1
    have hcptrE := evLoadPtrQ lc m rr 9 pb po pblk h9s hm 32 cbase
      (by omega) hcbase (hcptr (by omega))
    have hcountVal : EvE Gen.prog ⟨lc, m, rr⟩
        (.load (.int IntTy.u32) (.index cExpr (.var 11) 4))
        (.int IntTy.u32 (vals[i]'hilt).length) := by
      have hci : i < (vals.map List.length).length := by simpa using hilt
      have hbndc : cbase.o + i * 4 + 4 ≤ cblk.length := by
        have := hcounts.hbnd i hci; simpa using this
      have hidx := evIndexPtrVar lc m rr 11 cbase.b cbase.o i cblk cExpr 4 hcptrE h11s
        (by omega) hcblk
      have hv := hcounts.hval i hci
      have hload := evLoadIntAt lc m rr _ cbase.b (cbase.o + i * 4) cblk IntTy.u32 4
        (vals[i]'hilt).length hidx rfl hcblk
        (by omega) (hlens32 i hilt) (by simpa using hv)
      simpa [cExpr] using hload
    have hcntExpr : EvE Gen.prog ⟨lc, m, rr⟩ countExpr
        (.int IntTy.u32 (vals[i]'hilt).length) := by
      refine EvE.cond (bc := true) hcptrE ?_ ?_
      · simp [truthy]
      · simpa using hcountVal
    have hset12 : ExS Gen.prog ⟨lc, m, rr⟩ set12 Outcome.normal
        ⟨lc.upd 12 (.int IntTy.u32 (vals[i]'hilt).length), m, rr⟩ :=
      ExS.set (i := 12) hcntExpr
    let lcA := lc.upd 12 (.int IntTy.u32 (vals[i]'hilt).length)
    have hA9 : lcA 9 = lc 9 := by simp [lcA, Locals.upd]
    have hA11 : lcA 11 = lc 11 := by simp [lcA, Locals.upd]
    have hA3 : lcA 3 = lc 3 := by simp [lcA, Locals.upd]
    have hset13A : ExS Gen.prog ⟨lcA, m, rr⟩ set13 Outcome.normal
        ⟨lcA.upd 13 (.int IntTy.u32 0), m, rr⟩ :=
      ExS.set (i := 13)
        (EvE.cast (EvE.const (v := .int IntTy.i32 0)) evalCast_u32_i32_zero)
    let lcB := lcA.upd 13 (.int IntTy.u32 0)
    have hB9 : lcB 9 = some (.ptr pb po) := by
      rw [show lcB 9 = lcA 9 from by simp [lcB, Locals.upd]]
      rw [hA9]; exact h9s
    have hB11 : lcB 11 = some (.int IntTy.u32 i) := by
      rw [show lcB 11 = lcA 11 from by simp [lcB, Locals.upd]]
      rw [hA11]; exact h11s
    have hB12 : lcB 12 = some (.int IntTy.u32 (vals[i]'hilt).length) := by
      rw [show lcB 12 = lcA 12 from by simp [lcB, Locals.upd]]
      simp [lcA, Locals.upd]
    have hB13 : lcB 13 = some (.int IntTy.u32 0) := by simp [lcB, Locals.upd]
    have hB3 : lcB 3 = some (.int IntTy.u32 nAcc) := by
      rw [show lcB 3 = lcA 3 from by simp [lcB, Locals.upd]]
      rw [hA3]; exact h3s
    obtain ⟨st3, hLoop3, hMem3, h9_3, hFrame3, hRo3⟩ :=
      indices_loop3_exs (loc := lcB) (m := m) (ro := rr)
        (pb := pb) (po := po) (pblk := pblk)
        (tbase := tbase) (tblk := tblk)
        (tp := tpbase i) (tpblk := tpblk i)
        (vals := vals[i]'hilt) (ti := i) (tcount := (vals[i]'hilt).length)
        (nAcc := nAcc)
        hB9 hB11 hB12 hB13 hB3 hm (by omega) (htptr (by omega)) htbase htblk
        (by have := htbnd i hilt; omega)
        (by simpa using htp i hilt) (htpbase i hilt)
        (htarrm i hilt).hm (htarrm i hilt) rfl
        (hlens32 i hilt) hnacc32
    have h0_3 : st3.locals 9 = lc 9 := by
      rw [hFrame3 9 (by decide)]; show lcB 9 = lc 9; simp [lcB, lcA, Locals.upd]
    have h11_3 : st3.locals 11 = lc 11 := by
      rw [hFrame3 11 (by decide)]; show lcB 11 = lc 11; simp [lcB, lcA, Locals.upd]
    have h3_3 : st3.locals 3 = lc 3 := by
      rw [hFrame3 3 (by decide)]; show lcB 3 = lc 3; simp [lcB, lcA, Locals.upd]
    have hFr3 : ∀ j, j ≠ 11 → j ≠ 12 → j ≠ 13 → st3.locals j = lc j := by
      intro j h11 h12 h13
      rw [hFrame3 j (by omega)]
      show lcB j = lc j
      rw [show lcB j = lcA j from by simp [lcB, Locals.upd, h13]]
      rw [show lcA j = lc j from by simp [lcA, Locals.upd, h12]]
    have hpart3 : ExS Gen.prog ⟨lcA, m, rr⟩ part3
        (if (vals[i]'hilt).all (fun v => GlTF.validIdx v nAcc) then Outcome.normal
         else Outcome.ret (some (.int IntTy.i32 0))) st3 :=
      ExS.seq hset13A hLoop3
    by_cases hokv : (vals[i]'hilt).all (fun v => GlTF.validIdx v nAcc) = true
    · have hpart3N : ExS Gen.prog ⟨lcA, m, rr⟩ part3 Outcome.normal st3 := by
        simpa [hokv] using hpart3
      have hseq : ExS Gen.prog ⟨lc, m, rr⟩ body Outcome.normal st3 :=
        ExS.seq hite1 (ExS.seq hite2 (ExS.seq hset12 hpart3N))
      have hokT : okAt i = true := by
        simp [okAt, List.getElem?_eq_getElem hilt, hokv]
      exact ⟨st3, by simpa [hokT] using hseq, hMem3, hRo3, h0_3, h11_3, h3_3, hFr3⟩
    · have hokvF := Bool.eq_false_iff.mpr hokv
      have hpart3R : ExS Gen.prog ⟨lcA, m, rr⟩ part3
          (Outcome.ret (some (.int IntTy.i32 0))) st3 := by
        simpa [hokvF] using hpart3
      have hseq : ExS Gen.prog ⟨lc, m, rr⟩ body
          (Outcome.ret (some (.int IntTy.i32 0))) st3 :=
        ExS.seq hite1 (ExS.seq hite2 (ExS.seq hset12 hpart3R))
      have hokF : okAt i = false := by
        simp [okAt, List.getElem?_eq_getElem hilt, hokvF]
      exact ⟨st3, by simpa [hokF] using hseq, hMem3, hRo3, h0_3, h11_3, h3_3, hFr3⟩
  have hok : ∀ i st, i < vals.length → Inv i st → okAt i = true →
      ∃ stB stS, ExS Gen.prog st body Outcome.normal stB ∧
        ExS Gen.prog stB (incStmt 11) Outcome.normal stS ∧ Inv (i + 1) stS := by
    intro i st hilt hInv hOk
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, h9s, h11s, h3s, hfr, hro⟩
    dsimp at hmm h9s h11s h3s hfr hro
    subst mm
    obtain ⟨stB, hb, hMemB, hRoB, h9B, h11B, h3B, hFrB⟩ :=
      hbodyAny i lc rr hilt h9s h11s h3s
    have hbN : ExS Gen.prog ⟨lc, m, rr⟩ body Outcome.normal stB := by
      simpa [hOk] using hb
    cases stB with
    | mk lcB mmB rrB =>
      dsimp at hMemB hRoB h9B h11B h3B hFrB
      subst mmB
      subst rrB
      have h11v : lcB 11 = some (.int IntTy.u32 i) := by rw [h11B]; exact h11s
      have hstep := incStep_exs 11 lcB m rr i (by omega) (by omega) h11v
      refine ⟨⟨lcB, m, rr⟩, ⟨lcB.upd 11 (.int IntTy.u32 (i + 1)), m, rr⟩,
        hbN, hstep, ?_⟩
      refine ⟨rfl, ?_, ?_, ?_, ?_, hro⟩
      · show (lcB.upd 11 (.int IntTy.u32 (i + 1))) 9 = some (.ptr pb po)
        rw [show (lcB.upd 11 (.int IntTy.u32 (i + 1))) 9 = lcB 9 from by simp [Locals.upd]]
        rw [h9B]; exact h9s
      · simp [Locals.upd]
      · show (lcB.upd 11 (.int IntTy.u32 (i + 1))) 3 = some (.int IntTy.u32 nAcc)
        rw [show (lcB.upd 11 (.int IntTy.u32 (i + 1))) 3 = lcB 3 from by simp [Locals.upd]]
        rw [h3B]; exact h3s
      · intro j hj1 hj12 hj13
        show (lcB.upd 11 (.int IntTy.u32 (i + 1))) j = loc j
        rw [show (lcB.upd 11 (.int IntTy.u32 (i + 1))) j = lcB j from by
          simp [Locals.upd, hj1]]
        rw [hFrB j hj1 hj12 hj13]
        exact hfr j hj1 hj12 hj13
  have hfail : ∀ i st, i < vals.length → Inv i st → okAt i = false →
      ∃ stF, ExS Gen.prog st body
        (Outcome.ret (some (.int IntTy.i32 0))) stF ∧ Keep stF := by
    intro i st hilt hInv hOkF
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, h9s, h11s, h3s, hfr, hro⟩
    dsimp at hmm h9s h11s h3s hfr hro
    subst mm
    obtain ⟨stB, hb, hMemB, hRoB, h9B, h11B, h3B, hFrB⟩ :=
      hbodyAny i lc rr hilt h9s h11s h3s
    have hbR : ExS Gen.prog ⟨lc, m, rr⟩ body
        (Outcome.ret (some (.int IntTy.i32 0))) stB := by
      simpa [hOkF] using hb
    refine ⟨stB, hbR, hMemB, ?_, ?_, ?_, ?_⟩
    · rw [h9B]; exact h9s
    · rw [h3B]; exact h3s
    · intro j hj1 hj12 hj13
      rw [hFrB j hj1 hj12 hj13]; exact hfr j hj1 hj12 hj13
    · exact hRoB.trans hro
  have hkeep : ∀ i st, Inv i st → Keep st := by
    intro i st hInv
    exact ⟨hInv.1, hInv.2.1, hInv.2.2.2.1, hInv.2.2.2.2.1, hInv.2.2.2.2.2⟩
  have hloop := loop_exs_gen Gen.prog vals.length cond body (incStmt 11)
    okAt Inv Keep hcond hok hfail hkeep 0 ⟨loc, m, ro⟩ (by omega)
    ⟨rfl, h9, h11, h3, fun j _ _ _ => rfl, rfl⟩
  obtain ⟨st', hL, hKeep⟩ := hloop
  have hrange : okRange okAt vals.length 0 =
      vals.all (fun vs => vs.all (fun v => GlTF.validIdx v nAcc)) := by
    apply okRange_all
    intro i hi
    simp [okAt, List.getElem?_eq_getElem hi]
  refine ⟨st', ?_, hKeep.1, hKeep.2.1, hKeep.2.2.1, hKeep.2.2.2.1,
    hKeep.2.2.2.2⟩
  have hloopEq : Gen.tg3__indices_ok_loop4 =
      .loop (.ite cond body .brk) (incStmt 11) := by
    dsimp [cond, body, ite1, ite2, set12, set13, part3, countExpr, tExpr,
      cExpr, tptrExpr, incStmt]; rfl
  rw [hloopEq]
  simpa [hrange] using hL


theorem loop_exs_gen_cont
    (p : Prog) (n : Nat) (cond : Expr) (body step : Stmt)
    (okAt : Nat → Bool) (Inv : Nat → State → Prop) (Keep : State → Prop)
    (hcond : ∀ i st, i ≤ n → Inv i st →
      EvE p st cond (boolVal (decide (i < n))))
    (hok : ∀ i st, i < n → Inv i st → okAt i = true →
      ∃ stB oB stS, ExS p st body oB stB ∧ (oB = Outcome.normal ∨ oB = Outcome.cont) ∧
        ExS p stB step Outcome.normal stS ∧ Inv (i + 1) stS)
    (hfail : ∀ i st, i < n → Inv i st → okAt i = false →
      ∃ stF, ExS p st body (Outcome.ret (some (.int IntTy.i32 0))) stF ∧ Keep stF)
    (hkeep : ∀ i st, Inv i st → Keep st) :
    ∀ (start : Nat) (st : State), start ≤ n → Inv start st →
      ∃ st', ExS p st (.loop (.ite cond body .brk) step)
        (if okRange okAt (n - start) start then .normal
         else .ret (some (.int IntTy.i32 0))) st' ∧ Keep st' := by
  let aux : ∀ r start st, n - start = r → start ≤ n → Inv start st →
      ∃ st', ExS p st (.loop (.ite cond body .brk) step)
        (if okRange okAt (n - start) start then .normal
         else .ret (some (.int IntTy.i32 0))) st' ∧ Keep st' := by
    intro r
    induction r with
    | zero =>
      intro start st hr hle hInv
      have hc := hcond start st (by omega) hInv
      have hfalse : decide (start < n) = false := by
        have hs : start = n := by omega
        rw [hs]; simp
      have htr : truthy (boolVal (decide (start < n))) = .ok false := by
        simp [truthy_boolVal, hfalse]
      have hite : ExS p st (.ite cond body .brk) .brk st :=
        ExS.ite (a := body) (b := .brk) (bc := false) hc htr ExS.brk
      have hloop := ExS.loop_brk (body := .ite cond body .brk) (step := step) hite
      have hR : okRange okAt (n - start) start = true := by
        rw [hr]; simp [okRange]
      refine ⟨st, ?_, hkeep start st hInv⟩
      simpa [hR] using hloop
    | succ r ih =>
      intro start st hr hle hInv
      have hilt : start < n := by omega
      have hc := hcond start st (by omega) hInv
      have htrT : truthy (boolVal (decide (start < n))) = .ok true := by
        simp [truthy_boolVal, decide_eq_true_eq.mpr hilt]
      have hnr : n - start = r + 1 := hr
      by_cases hOk : okAt start = true
      · obtain ⟨stB, oB, stS, hb, hoB, hs, hInvS⟩ := hok start st hilt hInv hOk
        have hite : ExS p st (.ite cond body .brk) oB stB :=
          ExS.ite (a := body) (b := .brk) (bc := true) hc htrT hb
        have hsub : n - (start + 1) = r := by omega
        obtain ⟨st', hrec, hkeep'⟩ := ih (start + 1) stS hsub (by omega) hInvS
        have hloop := ExS.loop_next (body := .ite cond body .brk) (step := step)
          hite hoB hs hrec
        have hOkR : okRange okAt (n - start) start =
            okRange okAt (n - (start + 1)) (start + 1) := by
          rw [hnr, hsub]; simp [okRange, hOk]
        have hOut : (if okRange okAt (n - start) start then (Outcome.normal : Outcome)
            else Outcome.ret (some (.int IntTy.i32 0))) =
            (if okRange okAt (n - (start + 1)) (start + 1) then (Outcome.normal : Outcome)
            else Outcome.ret (some (.int IntTy.i32 0))) := by
          rw [hOkR]
        refine ⟨st', ?_, hkeep'⟩
        rw [hOut]
        exact hloop
      · have hOkF : okAt start = false := Bool.eq_false_iff.mpr hOk
        obtain ⟨stF, hb, hkeepF⟩ := hfail start st hilt hInv hOkF
        have hite : ExS p st (.ite cond body .brk)
            (.ret (some (.int IntTy.i32 0))) stF :=
          ExS.ite (a := body) (b := .brk) (bc := true) hc htrT hb
        have hloop := ExS.loop_ret (body := .ite cond body .brk) (step := step)
          (v := some (.int IntTy.i32 0)) hite
        have hOkR : okRange okAt (n - start) start = false := by
          rw [hnr]; simp [okRange, hOkF]
        refine ⟨stF, ?_, hkeepF⟩
        simpa [hOkR] using hloop
  exact fun start st hle hInv => aux (n - start) start st rfl hle hInv

def PrimAttrValues (p : Primitive) : List Int32 :=
  p.attributes.map (fun kv => kv.2)

def PrimTargetValues (p : Primitive) : List (List Int32) :=
  p.targets.map (fun t : List (Bytes × Int32) => t.map (fun kv : Bytes × Int32 => kv.2))

theorem evLoadPtrIndexNull (loc : Locals) (m : Mem) (ro : Bool)
    (base : Expr) (bf bq stride off j : Nat) (blk : Block)
    (hb : EvE Gen.prog ⟨loc, m, ro⟩ base (.ptr bf bq))
    (hj : loc j = some (.int IntTy.u32 off))
    (hm : m bf = some blk)
    (hbnd : bq + off * stride + 8 ≤ blk.length)
    (he : List.take 8 (List.drop (bq + off * stride) blk) =
      encodeLE 8 (ptrPack .null)) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.load .ptr (.index base (.var j) stride)) .null := by
  have hidx := evIndexPtrVar loc m ro j bf bq off blk base stride hb hj
    (by omega) hm
  have hload : load m .ptr (.ptr bf (bq + off * stride)) = .ok .null := by
    have h := load_ptr_of_block m bf blk (bq + off * stride)
      (ptrPack .null) hm (by omega) (by decide) he
    simp [ptrUnpack, ptrPack] at h
    exact h
  exact EvE.load hidx hload

theorem evLnotPtrFalse (loc : Locals) (m : Mem) (ro : Bool) (e : Expr)
    (b o : Nat) (hev : EvE Gen.prog ⟨loc, m, ro⟩ e (.ptr b o)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.un .lnot IntTy.i32 e) (boolVal false) := by
  refine EvE.un hev ?_
  simp [evalUn, truthy, boolVal]

theorem evLnotNullTrue (loc : Locals) (m : Mem) (ro : Bool) (e : Expr)
    (hev : EvE Gen.prog ⟨loc, m, ro⟩ e .null) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.un .lnot IntTy.i32 e) (boolVal true) := by
  refine EvE.un hev ?_
  simp [evalUn, truthy, boolVal]

def TargetSlot (m : Mem) (tblk : Block) (o i : Nat)
    (tp : Loc) (tpblk : Block) (vals : List Int32) : Prop :=
  (List.take 8 (List.drop (o + i * 8) tblk) = encodeLE 8 (ptrPack .null) ∧
      vals = []) ∨
  (List.take 8 (List.drop (o + i * 8) tblk) =
      encodeLE 8 (ptrPack (.ptr tp.b tp.o)) ∧ tp.Ok ∧
    I32FieldArrayAt m tp tpblk 24 16 vals)

theorem indices_loop4_nullptr_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (pb po : Nat) (pblk : Block) (nAcc : Nat)
    (h9 : loc 9 = some (.ptr pb po))
    (h11 : loc 11 = some (.int IntTy.u32 0))
    (h3 : loc 3 = some (.int IntTy.u32 nAcc))
    (hm : m pb = some pblk) (hbnd : po + 44 ≤ pblk.length)
    (hcount : List.take 4 (List.drop (po + 40) pblk) =
      encodeLE 4 0) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop4
      Outcome.normal st' ∧
      st'.mem = m ∧ st'.locals 9 = some (.ptr pb po) ∧
      st'.locals 11 = some (.int IntTy.u32 0) ∧
      st'.locals 3 = some (.int IntTy.u32 nAcc) ∧ st'.ro = ro := by
  let cond : Expr := .bin .lt (some IntTy.u32) (.var 11)
    (.load (.int IntTy.u32) (.field (.var 9) 40))
  let set12 : Stmt := .set 12 (.cond (.load .ptr (.field (.var 9) 32))
    (.load (.int IntTy.u32) (.index (.load .ptr (.field (.var 9) 32)) (.var 11) 4))
    (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
  let set13 : Stmt := .set 13 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))
  let ite1 : Stmt := .ite (.un .lnot IntTy.i32 (.load .ptr (.field (.var 9) 24)))
    .cont .skip
  let ite2 : Stmt := .ite (.un .lnot IntTy.i32
    (.load .ptr (.index (.load .ptr (.field (.var 9) 24)) (.var 11) 8))) .cont .skip
  let body : Stmt := .seq ite1 (.seq ite2 (.seq set12 (.seq set13 Gen.tg3__indices_ok_loop3)))
  have hcnt := evFieldU32 loc m ro 9 pb po pblk h9 hm 40 0
    (by omega) (by omega) hcount
  have hlt := evalBin_lt_u32 0 0 (by omega) (by omega)
  have hcond : EvE Gen.prog ⟨loc, m, ro⟩ cond (boolVal false) := by
    refine EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 11) h11)
      hcnt ?_
    simpa using hlt
  have htr : truthy (boolVal false) = .ok false := rfl
  have hite : ExS Gen.prog ⟨loc, m, ro⟩ (.ite cond body .brk) .brk ⟨loc, m, ro⟩ :=
    ExS.ite (a := body) (b := .brk) (bc := false) hcond htr ExS.brk
  have hloop := ExS.loop_brk (body := .ite cond body .brk) (step := incStmt 11) hite
  have hloopEq : Gen.tg3__indices_ok_loop4 =
      .loop (.ite cond body .brk) (incStmt 11) := by
    dsimp [cond, body, ite1, ite2, set12, set13, incStmt]; rfl
  refine ⟨⟨loc, m, ro⟩, ?_, rfl, h9, h11, h3, rfl⟩
  rw [hloopEq]
  exact hloop


theorem indices_loop4_slotnull_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (pb po : Nat) (pblk : Block)
    (tbase : Loc) (tblk : Block)
    (vals : List (List Int32)) (nAcc : Nat)
    (h9 : loc 9 = some (.ptr pb po))
    (h11 : loc 11 = some (.int IntTy.u32 0))
    (h3 : loc 3 = some (.int IntTy.u32 nAcc))
    (hm : m pb = some pblk) (hbnd : po + 44 ≤ pblk.length)
    (htptr : 0 < vals.length → List.take 8 (List.drop (po + 24) pblk) =
      encodeLE 8 (ptrPack (.ptr tbase.b tbase.o)))
    (htcount : List.take 4 (List.drop (po + 40) pblk) =
      encodeLE 4 vals.length)
    (htbase : tbase.Ok)
    (htblk : m tbase.b = some tblk)
    (htbnd : ∀ i (hi : i < vals.length), tbase.o + i * 8 + 8 ≤ tblk.length)
    (hslotnull : ∀ i (hi : i < vals.length),
      List.take 8 (List.drop (tbase.o + i * 8) tblk) = encodeLE 8 (ptrPack .null))
    (hvals : ∀ i (hi : i < vals.length), vals[i] = [])
    (hcnt32 : vals.length < 4294967296) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop4
      (if vals.all (fun vs => vs.all (fun v => GlTF.validIdx v nAcc))
       then Outcome.normal else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 9 = some (.ptr pb po) ∧
      st'.locals 3 = some (.int IntTy.u32 nAcc) ∧ st'.ro = ro := by
  let cond : Expr := .bin .lt (some IntTy.u32) (.var 11)
    (.load (.int IntTy.u32) (.field (.var 9) 40))
  let tExpr : Expr := .load .ptr (.field (.var 9) 24)
  let tptrExpr : Expr := .load .ptr (.index tExpr (.var 11) 8)
  let set12 : Stmt := .set 12 (.cond (.load .ptr (.field (.var 9) 32))
    (.load (.int IntTy.u32) (.index (.load .ptr (.field (.var 9) 32)) (.var 11) 4))
    (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
  let set13 : Stmt := .set 13 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))
  let ite1 : Stmt := .ite (.un .lnot IntTy.i32 tExpr) .cont .skip
  let ite2 : Stmt := .ite (.un .lnot IntTy.i32 tptrExpr) .cont .skip
  let body : Stmt := .seq ite1 (.seq ite2 (.seq set12 (.seq set13 Gen.tg3__indices_ok_loop3)))
  let okAt : Nat → Bool := fun i =>
    match vals[i]? with
    | some vs => vs.all (fun v => GlTF.validIdx v nAcc)
    | none => true
  let Inv : Nat → State → Prop := fun i st =>
    st.mem = m ∧ st.locals 9 = some (.ptr pb po) ∧
      st.locals 11 = some (.int IntTy.u32 i) ∧
      st.locals 3 = some (.int IntTy.u32 nAcc) ∧ st.ro = ro
  let Keep : State → Prop := fun st =>
    st.mem = m ∧ st.locals 9 = some (.ptr pb po) ∧
      st.locals 3 = some (.int IntTy.u32 nAcc) ∧ st.ro = ro
  have hcond : ∀ i st, i ≤ vals.length → Inv i st →
      EvE Gen.prog st cond (boolVal (decide (i < vals.length))) := by
    intro i st hle hInv
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, h9s, h11s, h3s, hro⟩
    dsimp at hmm h9s h11s h3s hro
    subst mm
    have hcnt := evFieldU32 lc m rr 9 pb po pblk h9s hm 40 vals.length
      (by omega) hcnt32 htcount
    exact EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 11) h11s) hcnt
      (evalBin_lt_u32 i vals.length (by omega) hcnt32)
  have hokAtTrue : ∀ i (hi : i < vals.length), okAt i = true := by
    intro i hi
    simp [okAt, List.getElem?_eq_getElem hi, hvals i hi]
  have hbody : ∀ i lc rr (hilt : i < vals.length),
      lc 9 = some (.ptr pb po) → lc 11 = some (.int IntTy.u32 i) →
      lc 3 = some (.int IntTy.u32 nAcc) →
      ∃ stB, ExS Gen.prog ⟨lc, m, rr⟩ body Outcome.cont stB ∧
        stB.mem = m ∧ stB.ro = rr ∧ stB.locals 9 = lc 9 ∧
        stB.locals 11 = lc 11 ∧ stB.locals 3 = lc 3 := by
    intro i lc rr hilt h9s h11s h3s
    have htpE := evLoadPtrQ lc m rr 9 pb po pblk h9s hm 24 tbase
      (by omega) htbase (htptr (by omega))
    have hl1 := evLnotPtrFalse lc m rr tExpr tbase.b tbase.o htpE
    have htr1 : truthy (boolVal false) = .ok false := rfl
    have hite1 : ExS Gen.prog ⟨lc, m, rr⟩ ite1 Outcome.normal ⟨lc, m, rr⟩ :=
      ExS.ite (a := .cont) (b := .skip) (bc := false) hl1 htr1 ExS.skip
    have htptrE : EvE Gen.prog ⟨lc, m, rr⟩ tptrExpr .null := by
      have h := evLoadPtrIndexNull lc m rr tExpr tbase.b tbase.o 8 i 11 tblk
        htpE h11s htblk (by have := htbnd i hilt; omega)
        (by simpa using hslotnull i hilt)
      simpa [tptrExpr] using h
    have hl2 := evLnotNullTrue lc m rr tptrExpr htptrE
    have htr2 : truthy (boolVal true) = .ok true := rfl
    have hite2 : ExS Gen.prog ⟨lc, m, rr⟩ ite2 Outcome.cont ⟨lc, m, rr⟩ :=
      ExS.ite (a := .cont) (b := .skip) (bc := true) hl2 htr2 ExS.cont
    have hseq2 : ExS Gen.prog ⟨lc, m, rr⟩
        (.seq ite2 (.seq set12 (.seq set13 Gen.tg3__indices_ok_loop3)))
        Outcome.cont ⟨lc, m, rr⟩ := ExS.seq_cont hite2
    have hwhole : ExS Gen.prog ⟨lc, m, rr⟩ body Outcome.cont ⟨lc, m, rr⟩ :=
      ExS.seq hite1 hseq2
    exact ⟨⟨lc, m, rr⟩, hwhole, rfl, rfl, rfl, rfl, rfl⟩
  have hok : ∀ i st, i < vals.length → Inv i st → okAt i = true →
      ∃ stB oB stS, ExS Gen.prog st body oB stB ∧
        (oB = Outcome.normal ∨ oB = Outcome.cont) ∧
        ExS Gen.prog stB (incStmt 11) Outcome.normal stS ∧ Inv (i + 1) stS := by
    intro i st hilt hInv hOk
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, h9s, h11s, h3s, hro⟩
    dsimp at hmm h9s h11s h3s hro
    subst mm
    obtain ⟨stB, hb, hMemB, hRoB, h9B, h11B, h3B⟩ :=
      hbody i lc rr hilt h9s h11s h3s
    cases stB with
    | mk lcB mmB rrB =>
      dsimp at hMemB hRoB h9B h11B h3B
      subst mmB
      subst rrB
      have h11v : lcB 11 = some (.int IntTy.u32 i) := by rw [h11B]; exact h11s
      have hstep := incStep_exs 11 lcB m rr i (by omega) (by omega) h11v
      refine ⟨⟨lcB, m, rr⟩, Outcome.cont, ⟨lcB.upd 11 (.int IntTy.u32 (i + 1)), m, rr⟩,
        hb, Or.inr rfl, hstep, ?_⟩
      refine ⟨rfl, ?_, ?_, ?_, hro⟩
      · show (lcB.upd 11 (.int IntTy.u32 (i + 1))) 9 = some (.ptr pb po)
        rw [show (lcB.upd 11 (.int IntTy.u32 (i + 1))) 9 = lcB 9 from by simp [Locals.upd]]
        rw [h9B]; exact h9s
      · simp [Locals.upd]
      · show (lcB.upd 11 (.int IntTy.u32 (i + 1))) 3 = some (.int IntTy.u32 nAcc)
        rw [show (lcB.upd 11 (.int IntTy.u32 (i + 1))) 3 = lcB 3 from by simp [Locals.upd]]
        rw [h3B]; exact h3s
  have hfail : ∀ i st, i < vals.length → Inv i st → okAt i = false →
      ∃ stF, ExS Gen.prog st body
        (Outcome.ret (some (.int IntTy.i32 0))) stF ∧ Keep stF := by
    intro i st hilt hInv hOkF
    have hT := hokAtTrue i hilt
    rw [hT] at hOkF
    exact absurd hOkF (by decide)
  have hkeep : ∀ i st, Inv i st → Keep st := by
    intro i st hInv; exact ⟨hInv.1, hInv.2.1, hInv.2.2.2.1, hInv.2.2.2.2⟩
  have hloop := loop_exs_gen_cont Gen.prog vals.length cond body (incStmt 11)
    okAt Inv Keep hcond hok hfail hkeep 0 ⟨loc, m, ro⟩ (by omega)
    ⟨rfl, h9, h11, h3, rfl⟩
  obtain ⟨st', hL, hKeep⟩ := hloop
  have hrange : okRange okAt vals.length 0 =
      vals.all (fun vs => vs.all (fun v => GlTF.validIdx v nAcc)) := by
    apply okRange_all
    intro i hi
    simp [okAt, List.getElem?_eq_getElem hi]
  have hall : vals.all (fun vs => vs.all (fun v => GlTF.validIdx v nAcc)) = true := by
    rw [List.all_eq_true]
    intro vs hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    simp [hvals i hi]
  have hloopEq : Gen.tg3__indices_ok_loop4 =
      .loop (.ite cond body .brk) (incStmt 11) := by
    dsimp [cond, body, ite1, ite2, set12, set13, tExpr, tptrExpr, incStmt]; rfl
  refine ⟨st', ?_, hKeep.1, hKeep.2.1, hKeep.2.2.1, hKeep.2.2.2⟩
  rw [hloopEq]
  simpa [hrange, hall] using hL

theorem indices_loop4_mixed_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (pb po : Nat) (pblk : Block)
    (tbase : Loc) (tblk : Block)
    (cbase : Loc) (cblk : Block)
    (tpbase : Nat → Loc) (tpblk : Nat → Block)
    (vals : List (List Int32)) (nAcc : Nat)
    (h9 : loc 9 = some (.ptr pb po))
    (h11 : loc 11 = some (.int IntTy.u32 0))
    (h3 : loc 3 = some (.int IntTy.u32 nAcc))
    (hm : m pb = some pblk) (hbnd : po + 44 ≤ pblk.length)
    (htptr : 0 < vals.length → List.take 8 (List.drop (po + 24) pblk) =
      encodeLE 8 (ptrPack (.ptr tbase.b tbase.o)))
    (hcptr : 0 < vals.length → List.take 8 (List.drop (po + 32) pblk) =
      encodeLE 8 (ptrPack (.ptr cbase.b cbase.o)))
    (htcount : List.take 4 (List.drop (po + 40) pblk) =
      encodeLE 4 vals.length)
    (htbase : tbase.Ok)
    (htblk : m tbase.b = some tblk)
    (htbnd : ∀ i (hi : i < vals.length), tbase.o + i * 8 + 8 ≤ tblk.length)
    (hcbase : cbase.Ok)
    (hcblk : m cbase.b = some cblk)
    (hcounts : U32ArrayAt m cbase cblk 4 0 (vals.map List.length))
    (hslot : ∀ i (hi : i < vals.length),
      TargetSlot m tblk tbase.o i (tpbase i) (tpblk i) vals[i])
    (hlen32 : ∀ i (hi : i < vals.length), vals[i].length < 4294967296)
    (hcnt32 : vals.length < 4294967296)
    (hnacc32 : nAcc < 4294967296) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop4
      (if vals.all (fun vs => vs.all (fun v => GlTF.validIdx v nAcc))
       then Outcome.normal else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 9 = some (.ptr pb po) ∧
      st'.locals 3 = some (.int IntTy.u32 nAcc) ∧
      (∀ j, j ≠ 11 → j ≠ 12 → j ≠ 13 → st'.locals j = loc j) ∧ st'.ro = ro := by
  let cond : Expr := .bin .lt (some IntTy.u32) (.var 11)
    (.load (.int IntTy.u32) (.field (.var 9) 40))
  let tExpr : Expr := .load .ptr (.field (.var 9) 24)
  let cExpr : Expr := .load .ptr (.field (.var 9) 32)
  let tptrExpr : Expr := .load .ptr (.index tExpr (.var 11) 8)
  let countExpr : Expr := .cond cExpr
    (.load (.int IntTy.u32) (.index cExpr (.var 11) 4))
    (.cast IntTy.u32 (.const (.int IntTy.i32 0)))
  let set12 : Stmt := .set 12 countExpr
  let set13 : Stmt := .set 13 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))
  let part3 : Stmt := .seq set13 Gen.tg3__indices_ok_loop3
  let ite1 : Stmt := .ite (.un .lnot IntTy.i32 tExpr) .cont .skip
  let ite2 : Stmt := .ite (.un .lnot IntTy.i32 tptrExpr) .cont .skip
  let body : Stmt := .seq ite1 (.seq ite2 (.seq set12 part3))
  let okAt : Nat → Bool := fun i =>
    match vals[i]? with
    | some vs => vs.all (fun v => GlTF.validIdx v nAcc)
    | none => true
  let Inv : Nat → State → Prop := fun i st =>
    st.mem = m ∧ st.locals 9 = some (.ptr pb po) ∧
      st.locals 11 = some (.int IntTy.u32 i) ∧
      st.locals 3 = some (.int IntTy.u32 nAcc) ∧
      (∀ j, j ≠ 11 → j ≠ 12 → j ≠ 13 → st.locals j = loc j) ∧ st.ro = ro
  let Keep : State → Prop := fun st =>
    st.mem = m ∧ st.locals 9 = some (.ptr pb po) ∧
      st.locals 3 = some (.int IntTy.u32 nAcc) ∧
      (∀ j, j ≠ 11 → j ≠ 12 → j ≠ 13 → st.locals j = loc j) ∧ st.ro = ro
  have hcond : ∀ i st, i ≤ vals.length → Inv i st →
      EvE Gen.prog st cond (boolVal (decide (i < vals.length))) := by
    intro i st hle hInv
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, h9s, h11s, h3s, hfr, hro⟩
    dsimp at hmm h9s h11s h3s hfr hro
    subst mm
    have hcnt := evFieldU32 lc m rr 9 pb po pblk h9s hm 40 vals.length
      (by omega) hcnt32 htcount
    exact EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 11) h11s) hcnt
      (evalBin_lt_u32 i vals.length (by omega) hcnt32)
  have hbodyAny : ∀ i lc rr (hilt : i < vals.length),
      lc 9 = some (.ptr pb po) → lc 11 = some (.int IntTy.u32 i) →
      lc 3 = some (.int IntTy.u32 nAcc) →
      ∃ stB oB, ExS Gen.prog ⟨lc, m, rr⟩ body oB stB ∧
        ((oB = Outcome.cont ∧ okAt i = true) ∨
         oB = (if okAt i then Outcome.normal
               else Outcome.ret (some (.int IntTy.i32 0)))) ∧
        stB.mem = m ∧ stB.ro = rr ∧ stB.locals 9 = lc 9 ∧
        stB.locals 11 = lc 11 ∧ stB.locals 3 = lc 3 ∧
        (∀ j, j ≠ 11 → j ≠ 12 → j ≠ 13 → stB.locals j = lc j) := by
    intro i lc rr hilt h9s h11s h3s
    have htpE := evLoadPtrQ lc m rr 9 pb po pblk h9s hm 24 tbase
      (by omega) htbase (htptr (by omega))
    have hl1 := evLnotPtrFalse lc m rr tExpr tbase.b tbase.o htpE
    have hite1 : ExS Gen.prog ⟨lc, m, rr⟩ ite1 Outcome.normal ⟨lc, m, rr⟩ :=
      ExS.ite (a := .cont) (b := .skip) (bc := false) hl1
        (by rfl) ExS.skip
    rcases hslot i hilt with ⟨hnull, hveq⟩ | ⟨hptr, htpb, harr⟩
    · -- null slot: continue
      have htptrE : EvE Gen.prog ⟨lc, m, rr⟩ tptrExpr .null := by
        have h := evLoadPtrIndexNull lc m rr tExpr tbase.b tbase.o 8 i 11 tblk
          htpE h11s htblk (by have := htbnd i hilt; omega)
          (by simpa using hnull)
        simpa [tptrExpr] using h
      have hl2 := evLnotNullTrue lc m rr tptrExpr htptrE
      have hite2 : ExS Gen.prog ⟨lc, m, rr⟩ ite2 Outcome.cont ⟨lc, m, rr⟩ :=
        ExS.ite (a := .cont) (b := .skip) (bc := true) hl2 (by rfl) ExS.cont
      have hseq2 : ExS Gen.prog ⟨lc, m, rr⟩
          (.seq ite2 (.seq set12 part3)) Outcome.cont ⟨lc, m, rr⟩ := by
        obtain ⟨K, hK⟩ := hite2
        exact ⟨K + 1, fun n hn => by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have h := hK m (by omega)
          simp [execStmt, h]⟩
      have hwhole : ExS Gen.prog ⟨lc, m, rr⟩ body Outcome.cont ⟨lc, m, rr⟩ :=
        ExS.seq hite1 hseq2
      have hokT : okAt i = true := by
        simp [okAt, List.getElem?_eq_getElem hilt, hveq]
      exact ⟨⟨lc, m, rr⟩, Outcome.cont, hwhole, Or.inl ⟨rfl, hokT⟩,
        rfl, rfl, rfl, rfl, rfl, fun j _ _ _ => rfl⟩
    · -- non-null slot: usual checks
      have htpPtr : EvE Gen.prog ⟨lc, m, rr⟩ tptrExpr (.ptr (tpbase i).b (tpbase i).o) := by
        have h := evLoadPtrIndex lc m rr tExpr tbase.b tbase.o 8 i 11 (tpbase i) tblk
          htpE h11s htblk (by have := htbnd i hilt; omega) htpb
          (by simpa using hptr)
        simpa [tptrExpr] using h
      have hl2 := evLnotPtrFalse lc m rr tptrExpr (tpbase i).b (tpbase i).o htpPtr
      have hite2 : ExS Gen.prog ⟨lc, m, rr⟩ ite2 Outcome.normal ⟨lc, m, rr⟩ :=
        ExS.ite (a := .cont) (b := .skip) (bc := false) hl2
          (by rfl) ExS.skip
      have hcptrE := evLoadPtrQ lc m rr 9 pb po pblk h9s hm 32 cbase
        (by omega) hcbase (hcptr (by omega))
      have hcountVal : EvE Gen.prog ⟨lc, m, rr⟩
          (.load (.int IntTy.u32) (.index cExpr (.var 11) 4))
          (.int IntTy.u32 (vals[i]'hilt).length) := by
        have hci : i < (vals.map List.length).length := by simpa using hilt
        have hbndc : cbase.o + i * 4 + 4 ≤ cblk.length := by
          have := hcounts.hbnd i hci; simpa using this
        have hidx := evIndexPtrVar lc m rr 11 cbase.b cbase.o i cblk cExpr 4 hcptrE h11s
          (by omega) hcblk
        have hv := hcounts.hval i hci
        have hload := evLoadIntAt lc m rr _ cbase.b (cbase.o + i * 4) cblk IntTy.u32 4
          (vals[i]'hilt).length hidx rfl hcblk
          (by omega) (hlen32 i hilt) (by simpa using hv)
        simpa [cExpr] using hload
      have hcntExpr : EvE Gen.prog ⟨lc, m, rr⟩ countExpr
          (.int IntTy.u32 (vals[i]'hilt).length) := by
        refine EvE.cond (bc := true) hcptrE ?_ ?_
        · simp [truthy]
        · simpa using hcountVal
      have hset12 : ExS Gen.prog ⟨lc, m, rr⟩ set12 Outcome.normal
          ⟨lc.upd 12 (.int IntTy.u32 (vals[i]'hilt).length), m, rr⟩ :=
        ExS.set (i := 12) hcntExpr
      let lcA := lc.upd 12 (.int IntTy.u32 (vals[i]'hilt).length)
      have hA9 : lcA 9 = lc 9 := by simp [lcA, Locals.upd]
      have hA11 : lcA 11 = lc 11 := by simp [lcA, Locals.upd]
      have hA3 : lcA 3 = lc 3 := by simp [lcA, Locals.upd]
      have hset13A : ExS Gen.prog ⟨lcA, m, rr⟩ set13 Outcome.normal
          ⟨lcA.upd 13 (.int IntTy.u32 0), m, rr⟩ :=
        ExS.set (i := 13)
          (EvE.cast (EvE.const (v := .int IntTy.i32 0)) evalCast_u32_i32_zero)
      let lcB := lcA.upd 13 (.int IntTy.u32 0)
      have hB9 : lcB 9 = some (.ptr pb po) := by
        rw [show lcB 9 = lcA 9 from by simp [lcB, Locals.upd]]
        rw [hA9]; exact h9s
      have hB11 : lcB 11 = some (.int IntTy.u32 i) := by
        rw [show lcB 11 = lcA 11 from by simp [lcB, Locals.upd]]
        rw [hA11]; exact h11s
      have hB12 : lcB 12 = some (.int IntTy.u32 (vals[i]'hilt).length) := by
        rw [show lcB 12 = lcA 12 from by simp [lcB, Locals.upd]]
        simp [lcA, Locals.upd]
      have hB13 : lcB 13 = some (.int IntTy.u32 0) := by simp [lcB, Locals.upd]
      have hB3 : lcB 3 = some (.int IntTy.u32 nAcc) := by
        rw [show lcB 3 = lcA 3 from by simp [lcB, Locals.upd]]
        rw [hA3]; exact h3s
      obtain ⟨st3, hLoop3, hMem3, h9_3, hFrame3, hRo3⟩ :=
        indices_loop3_exs (loc := lcB) (m := m) (ro := rr)
          (pb := pb) (po := po) (pblk := pblk)
          (tbase := tbase) (tblk := tblk)
          (tp := tpbase i) (tpblk := tpblk i)
          (vals := vals[i]'hilt) (ti := i) (tcount := (vals[i]'hilt).length)
          (nAcc := nAcc)
          hB9 hB11 hB12 hB13 hB3 hm (by omega) (htptr (by omega)) htbase htblk
          (by have := htbnd i hilt; omega)
          (by simpa using hptr) htpb harr.hm harr rfl
          (hlen32 i hilt) hnacc32
      have h0_3 : st3.locals 9 = lc 9 := by
        rw [hFrame3 9 (by decide)]; show lcB 9 = lc 9; simp [lcB, lcA, Locals.upd]
      have h11_3 : st3.locals 11 = lc 11 := by
        rw [hFrame3 11 (by decide)]; show lcB 11 = lc 11; simp [lcB, lcA, Locals.upd]
      have h3_3 : st3.locals 3 = lc 3 := by
        rw [hFrame3 3 (by decide)]; show lcB 3 = lc 3; simp [lcB, lcA, Locals.upd]
      have hFr3 : ∀ j, j ≠ 11 → j ≠ 12 → j ≠ 13 → st3.locals j = lc j := by
        intro j h11' h12 h13
        rw [hFrame3 j (by omega)]
        show lcB j = lc j
        rw [show lcB j = lcA j from by simp [lcB, Locals.upd, h13]]
        rw [show lcA j = lc j from by simp [lcA, Locals.upd, h12]]
      have hpart3 : ExS Gen.prog ⟨lcA, m, rr⟩ part3
          (if (vals[i]'hilt).all (fun v => GlTF.validIdx v nAcc) then Outcome.normal
           else Outcome.ret (some (.int IntTy.i32 0))) st3 :=
        ExS.seq hset13A hLoop3
      by_cases hokv : (vals[i]'hilt).all (fun v => GlTF.validIdx v nAcc) = true
      · have hpart3N : ExS Gen.prog ⟨lcA, m, rr⟩ part3 Outcome.normal st3 := by
          simpa [hokv] using hpart3
        have hseq : ExS Gen.prog ⟨lc, m, rr⟩ body Outcome.normal st3 :=
          ExS.seq hite1 (ExS.seq hite2 (ExS.seq hset12 hpart3N))
        have hokT : okAt i = true := by
          simp [okAt, List.getElem?_eq_getElem hilt, hokv]
        exact ⟨st3, Outcome.normal, hseq, Or.inr (by simp [hokT]),
          hMem3, hRo3, h0_3, h11_3, h3_3, hFr3⟩
      · have hokvF := Bool.eq_false_iff.mpr hokv
        have hpart3R : ExS Gen.prog ⟨lcA, m, rr⟩ part3
            (Outcome.ret (some (.int IntTy.i32 0))) st3 := by
          simpa [hokvF] using hpart3
        have hseq : ExS Gen.prog ⟨lc, m, rr⟩ body
            (Outcome.ret (some (.int IntTy.i32 0))) st3 :=
          ExS.seq hite1 (ExS.seq hite2 (ExS.seq hset12 hpart3R))
        have hokF : okAt i = false := by
          simp [okAt, List.getElem?_eq_getElem hilt, hokvF]
        exact ⟨st3, Outcome.ret (some (.int IntTy.i32 0)), hseq,
          Or.inr (by simp [hokF]), hMem3, hRo3, h0_3, h11_3, h3_3, hFr3⟩
  have hok : ∀ i st, i < vals.length → Inv i st → okAt i = true →
      ∃ stB oB stS, ExS Gen.prog st body oB stB ∧
        (oB = Outcome.normal ∨ oB = Outcome.cont) ∧
        ExS Gen.prog stB (incStmt 11) Outcome.normal stS ∧ Inv (i + 1) stS := by
    intro i st hilt hInv hOk
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, h9s, h11s, h3s, hfr, hro⟩
    dsimp at hmm h9s h11s h3s hfr hro
    subst mm
    obtain ⟨stB, oB, hb, hor, hMemB, hRoB, h9B, h11B, h3B, hFrB⟩ :=
      hbodyAny i lc rr hilt h9s h11s h3s
    cases stB with
    | mk lcB mmB rrB =>
      dsimp at hMemB hRoB h9B h11B h3B hFrB
      subst mmB
      subst rrB
      have h11v : lcB 11 = some (.int IntTy.u32 i) := by rw [h11B]; exact h11s
      have hstep := incStep_exs 11 lcB m rr i (by omega) (by omega) h11v
      refine ⟨⟨lcB, m, rr⟩, oB, ⟨lcB.upd 11 (.int IntTy.u32 (i + 1)), m, rr⟩,
        hb, ?_, hstep, ?_⟩
      · rcases hor with ⟨rfl, _⟩ | hc
        · exact Or.inr rfl
        · have : oB = Outcome.normal := by rw [hc]; simp [hOk]
          exact Or.inl this
      · refine ⟨rfl, ?_, ?_, ?_, ?_, hro⟩
        · show (lcB.upd 11 (.int IntTy.u32 (i + 1))) 9 = some (.ptr pb po)
          rw [show (lcB.upd 11 (.int IntTy.u32 (i + 1))) 9 = lcB 9 from by simp [Locals.upd]]
          rw [h9B]; exact h9s
        · simp [Locals.upd]
        · show (lcB.upd 11 (.int IntTy.u32 (i + 1))) 3 = some (.int IntTy.u32 nAcc)
          rw [show (lcB.upd 11 (.int IntTy.u32 (i + 1))) 3 = lcB 3 from by simp [Locals.upd]]
          rw [h3B]; exact h3s
        · intro j hj1 hj12 hj13
          show (lcB.upd 11 (.int IntTy.u32 (i + 1))) j = loc j
          rw [show (lcB.upd 11 (.int IntTy.u32 (i + 1))) j = lcB j from by
            simp [Locals.upd, hj1]]
          rw [hFrB j hj1 hj12 hj13]
          exact hfr j hj1 hj12 hj13
  have hfail : ∀ i st, i < vals.length → Inv i st → okAt i = false →
      ∃ stF, ExS Gen.prog st body
        (Outcome.ret (some (.int IntTy.i32 0))) stF ∧ Keep stF := by
    intro i st hilt hInv hOkF
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, h9s, h11s, h3s, hfr, hro⟩
    dsimp at hmm h9s h11s h3s hfr hro
    subst mm
    obtain ⟨stB, oB, hb, hor, hMemB, hRoB, h9B, h11B, h3B, hFrB⟩ :=
      hbodyAny i lc rr hilt h9s h11s h3s
    rcases hor with ⟨rfl, hokT⟩ | hc
    · rw [hOkF] at hokT; exact absurd hokT (by decide)
    · have ho : oB = Outcome.ret (some (.int IntTy.i32 0)) := by
        rw [hc]; simp [hOkF]
      have hbR : ExS Gen.prog ⟨lc, m, rr⟩ body
          (Outcome.ret (some (.int IntTy.i32 0))) stB := by
        rw [ho] at hb; exact hb
      refine ⟨stB, hbR, hMemB, ?_, ?_, ?_, hRoB.trans hro⟩
      · rw [h9B]; exact h9s
      · rw [h3B]; exact h3s
      · intro j hj1 hj12 hj13
        rw [hFrB j hj1 hj12 hj13]; exact hfr j hj1 hj12 hj13
  have hkeep : ∀ i st, Inv i st → Keep st := by
    intro i st hInv
    exact ⟨hInv.1, hInv.2.1, hInv.2.2.2.1, hInv.2.2.2.2.1, hInv.2.2.2.2.2⟩
  have hloop := loop_exs_gen_cont Gen.prog vals.length cond body (incStmt 11)
    okAt Inv Keep hcond hok hfail hkeep 0 ⟨loc, m, ro⟩ (by omega)
    ⟨rfl, h9, h11, h3, fun j _ _ _ => rfl, rfl⟩
  obtain ⟨st', hL, hKeep⟩ := hloop
  have hrange : okRange okAt vals.length 0 =
      vals.all (fun vs => vs.all (fun v => GlTF.validIdx v nAcc)) := by
    apply okRange_all
    intro i hi
    simp [okAt, List.getElem?_eq_getElem hi]
  refine ⟨st', ?_, hKeep.1, hKeep.2.1, hKeep.2.2.1, hKeep.2.2.2.1,
    hKeep.2.2.2.2⟩
  have hloopEq : Gen.tg3__indices_ok_loop4 =
      .loop (.ite cond body .brk) (incStmt 11) := by
    dsimp [cond, body, ite1, ite2, set12, set13, part3, countExpr, tExpr,
      cExpr, tptrExpr, incStmt]; rfl
  rw [hloopEq]
  simpa [hrange] using hL

theorem indices_default_check_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block) (mo : Model)
    (h0 : loc 0 = some (.ptr mp mq))
    (hm : m mp = some mblk) (hmblk : mq + 296 ≤ mblk.length)
    (hdef : List.take 4 (List.drop (mq + 292) mblk) =
      encodeLE 4 (GlTF.wrap32 mo.defaultScene))
    (hscene : List.take 4 (List.drop (mq + 208) mblk) =
      encodeLE 4 mo.scenes.length)
    (hsc32 : mo.scenes.length < 4294967296) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩
      (.ite (.land
        (.bin .ne (some IntTy.i32)
          (.load (.int IntTy.i32) (.field (.var 0) 292))
          (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
        (.un .lnot IntTy.i32
          (.call 19
            [.load (.int IntTy.i32) (.field (.var 0) 292),
             .load (.int IntTy.u32) (.field (.var 0) 208)])))
        (.ret (some (.const (.int IntTy.i32 0)))) .skip)
      (if GlTF.validOptIdx mo.defaultScene mo.scenes.length
       then Outcome.normal else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 0 = loc 0 ∧ st'.ro = ro := by
  let defE : Expr := .load (.int IntTy.i32) (.field (.var 0) 292)
  let scE : Expr := .load (.int IntTy.u32) (.field (.var 0) 208)
  let neE : Expr := .bin .ne (some IntTy.i32) defE
    (.un .neg IntTy.i32 (.const (.int IntTy.i32 1)))
  let callE : Expr := .call 19 [defE, scE]
  let lnotE : Expr := .un .lnot IntTy.i32 callE
  let condE : Expr := .land neE lnotE
  have hf := evFieldPtr loc m ro 0 mp mq mblk h0 hm 292 (by omega)
  have hdefE : EvE Gen.prog ⟨loc, m, ro⟩ defE
      (.int IntTy.i32 (GlTF.wrap32 mo.defaultScene)) :=
    evLoadIntAt loc m ro _ mp (mq + 292) mblk IntTy.i32 4
      (GlTF.wrap32 mo.defaultScene) hf rfl hm (by omega)
      (t3_w32 mo.defaultScene) hdef
  have hscE : EvE Gen.prog ⟨loc, m, ro⟩ scE (.int IntTy.u32 mo.scenes.length) :=
    evFieldU32 loc m ro 0 mp mq mblk h0 hm 208 mo.scenes.length
      (by omega) hsc32 hscene
  have hnegE : EvE Gen.prog ⟨loc, m, ro⟩
      (.un .neg IntTy.i32 (.const (.int IntTy.i32 1)))
      (.int IntTy.i32 4294967295) :=
    EvE.un (EvE.const _) evalUn_neg_i32_one
  have hcall : EvE Gen.prog ⟨loc, m, ro⟩ callE
      (.int IntTy.i32
        (if GlTF.validOptIdx mo.defaultScene mo.scenes.length then 1 else 0)) :=
    evCallOptIdxOk loc m ro defE scE mo.defaultScene mo.scenes.length
      hsc32 hdefE hscE
  have hlnot : EvE Gen.prog ⟨loc, m, ro⟩ lnotE
      (boolVal (!(GlTF.validOptIdx mo.defaultScene mo.scenes.length))) := by
    have h := evLnotBool loc m ro callE
      (GlTF.validOptIdx mo.defaultScene mo.scenes.length)
      (by simpa [boolVal] using hcall)
    simpa using h
  have hneVal : IntTy.toInt IntTy.i32 (GlTF.wrap32 mo.defaultScene) =
      IntTy.toInt IntTy.i32 4294967295 ↔
      GlTF.wrap32 mo.defaultScene = 4294967295 := by
    have h2 : IntTy.toInt IntTy.i32 4294967295 = -1 := by
      rw [toInt_i32_eq _ (by decide)]
      decide
    rw [toInt_i32_wrap32' mo.defaultScene, h2, int32_toInt_neg_one,
      wrap32_eq_max]
  have hne : EvE Gen.prog ⟨loc, m, ro⟩ neE
      (boolVal (IntTy.toInt IntTy.i32 (GlTF.wrap32 mo.defaultScene) ≠
        IntTy.toInt IntTy.i32 4294967295)) := by
    have h := EvE.bin hdefE hnegE
      (evalBin_ne_i32_gen (GlTF.wrap32 mo.defaultScene) 4294967295
        (t3_w32 mo.defaultScene) (by decide))
    simpa [neE] using h
  by_cases hv : GlTF.validOptIdx mo.defaultScene mo.scenes.length = true
  · have hcondF : EvE Gen.prog ⟨loc, m, ro⟩ condE (boolVal false) := by
      have hlF : EvE Gen.prog ⟨loc, m, ro⟩ lnotE (boolVal false) := by
        have hb : (!(GlTF.validOptIdx mo.defaultScene mo.scenes.length)) = false := by
          simp [hv]
        simpa [hb] using hlnot
      by_cases hw : GlTF.wrap32 mo.defaultScene = 4294967295
      · have hneF : EvE Gen.prog ⟨loc, m, ro⟩ neE (boolVal false) := by
          have hbb : (IntTy.toInt IntTy.i32 (GlTF.wrap32 mo.defaultScene) ≠
              IntTy.toInt IntTy.i32 4294967295) = false := by
            simp [hneVal, hw]
          simpa [neE, hbb] using hne
        exact EvE.land_false hneF rfl
      · have hneT : EvE Gen.prog ⟨loc, m, ro⟩ neE (boolVal true) := by
          have hbb : (IntTy.toInt IntTy.i32 (GlTF.wrap32 mo.defaultScene) ≠
              IntTy.toInt IntTy.i32 4294967295) = true := by
            simp [hneVal, hw]
          simpa [neE, hbb] using hne
        exact EvE.land_true hneT rfl hlF rfl
    have hite : ExS Gen.prog ⟨loc, m, ro⟩
        (.ite condE (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        Outcome.normal ⟨loc, m, ro⟩ :=
      ExS.ite (a := _) (b := .skip) (bc := false) hcondF rfl ExS.skip
    refine ⟨⟨loc, m, ro⟩, ?_, rfl, rfl, rfl⟩
    simpa [hv] using hite
  · have hvF := Bool.eq_false_iff.mpr hv
    have hw : GlTF.wrap32 mo.defaultScene ≠ 4294967295 := by
      intro h
      have hi : mo.defaultScene = -1 := (wrap32_eq_max _).mp h
      rw [hi] at hvF
      simp [GlTF.validOptIdx] at hvF
    have hneT : EvE Gen.prog ⟨loc, m, ro⟩ neE (boolVal true) := by
      have hbb : (IntTy.toInt IntTy.i32 (GlTF.wrap32 mo.defaultScene) ≠
          IntTy.toInt IntTy.i32 4294967295) = true := by
        simp [hneVal, hw]
      simpa [neE, hbb] using hne
    have hlT : EvE Gen.prog ⟨loc, m, ro⟩ lnotE (boolVal true) := by
      have hb : (!(GlTF.validOptIdx mo.defaultScene mo.scenes.length)) = true := by
        simp [hvF]
      simpa [hb] using hlnot
    have hcondT : EvE Gen.prog ⟨loc, m, ro⟩ condE (boolVal true) :=
      EvE.land_true hneT rfl hlT rfl
    have hite : ExS Gen.prog ⟨loc, m, ro⟩
        (.ite condE (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        (Outcome.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ :=
      ExS.ite (a := _) (b := .skip) (bc := true) hcondT rfl
        (ExS.ret (EvE.const (v := .int IntTy.i32 0)))
    refine ⟨⟨loc, m, ro⟩, ?_, rfl, rfl, rfl⟩
    simpa [hvF] using hite

structure PrimitiveArrayAt (m : Mem) (base : Loc) (blk : Block)
    (prims : List Primitive)
    (abase : Nat → Loc) (ablk : Nat → Block)
    (tbase : Nat → Loc) (tblk : Nat → Block)
    (cbase : Nat → Loc) (cblk : Nat → Block)
    (tpbase : Nat → Nat → Loc) (tpblk : Nat → Nat → Block) : Prop where
  hm : m base.b = some blk
  hbnd : ∀ i (hi : i < prims.length), base.o + i * 120 + 44 ≤ blk.length
  hmat : ∀ i (hi : i < prims.length),
    List.take 4 (List.drop (base.o + i * 120 + 12) blk) =
      encodeLE 4 (GlTF.wrap32 prims[i].material)
  hind : ∀ i (hi : i < prims.length),
    List.take 4 (List.drop (base.o + i * 120 + 16) blk) =
      encodeLE 4 (GlTF.wrap32 prims[i].indices)
  hattrptr : ∀ i (hi : i < prims.length),
    0 < (PrimAttrValues prims[i]).length → List.take 8 (List.drop (base.o + i * 120 + 0) blk) =
      encodeLE 8 (ptrPack (.ptr (abase i).b (abase i).o))
  habase : ∀ i (hi : i < prims.length), (abase i).Ok
  hattrCount : ∀ i (hi : i < prims.length),
    List.take 4 (List.drop (base.o + i * 120 + 8) blk) =
      encodeLE 4 (PrimAttrValues prims[i]).length
  hattrLen32 : ∀ i (hi : i < prims.length),
    (PrimAttrValues prims[i]).length < 4294967296
  hattrs : ∀ i (hi : i < prims.length),
    I32FieldArrayAt m (abase i) (ablk i) 24 16
      (PrimAttrValues prims[i])
  htptr : ∀ i (hi : i < prims.length),
    0 < (PrimTargetValues prims[i]).length → List.take 8 (List.drop (base.o + i * 120 + 24) blk) =
      encodeLE 8 (ptrPack (.ptr (tbase i).b (tbase i).o))
  hcptr : ∀ i (hi : i < prims.length),
    0 < (PrimTargetValues prims[i]).length → List.take 8 (List.drop (base.o + i * 120 + 32) blk) =
      encodeLE 8 (ptrPack (.ptr (cbase i).b (cbase i).o))
  htcount : ∀ i (hi : i < prims.length),
    List.take 4 (List.drop (base.o + i * 120 + 40) blk) =
      encodeLE 4 (PrimTargetValues prims[i]).length
  htcnt32 : ∀ i (hi : i < prims.length),
    (PrimTargetValues prims[i]).length < 4294967296
  htbase : ∀ i (hi : i < prims.length), (tbase i).Ok
  htblk : ∀ i (hi : i < prims.length), m (tbase i).b = some (tblk i)
  htbnd : ∀ i (hi : i < prims.length) j
    (hj : j < (PrimTargetValues prims[i]).length),
    (tbase i).o + j * 8 + 8 ≤ (tblk i).length
  hslot : ∀ i (hi : i < prims.length) j
    (hj : j < (PrimTargetValues prims[i]).length),
    TargetSlot m (tblk i) (tbase i).o j (tpbase i j) (tpblk i j)
      ((PrimTargetValues prims[i])[j]'hj)
  hcbase : ∀ i (hi : i < prims.length), (cbase i).Ok
  hcblk : ∀ i (hi : i < prims.length), m (cbase i).b = some (cblk i)
  hcounts : ∀ i (hi : i < prims.length),
    U32ArrayAt m (cbase i) (cblk i) 4 0
      (((PrimTargetValues prims[i]).map List.length))
  hlen32 : ∀ i (hi : i < prims.length) j
    (hj : j < (PrimTargetValues prims[i]).length),
    (((PrimTargetValues prims[i])[j]'hj).length) < 4294967296

theorem indices_loop5_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block)
    (meshbase meshq : Nat) (meshblk : Block)
    (primBase : Loc) (primBlk : Block)
    (prims : List Primitive)
    (abase : Nat → Loc) (ablk : Nat → Block)
    (tbase : Nat → Loc) (tblk : Nat → Block)
    (cbase : Nat → Loc) (cblk : Nat → Block)
    (tpbase : Nat → Nat → Loc) (tpblk : Nat → Nat → Block)
    (nAcc nMat : Nat)
    (h0 : loc 0 = some (.ptr mp mq))
    (h2 : loc 2 = some (.int IntTy.u32 0))
    (h3 : loc 3 = some (.int IntTy.u32 nAcc))
    (h8 : loc 8 = some (.ptr meshbase meshq))
    (hmM : m mp = some mblk) (hmMb : mq + 84 ≤ mblk.length)
    (hmatcountM : List.take 4 (List.drop (mq + 80) mblk) = encodeLE 4 nMat)
    (hnmat32 : nMat < 4294967296)
    (hnacc32 : nAcc < 4294967296)
    (hmMesh : m meshbase = some meshblk) (hmMeshb : meshq + 28 ≤ meshblk.length)
    (hmeshptr : 0 < prims.length → List.take 8 (List.drop (meshq + 16) meshblk) =
      encodeLE 8 (ptrPack (.ptr primBase.b primBase.o)))
    (hprimBase : primBase.Ok)
    (hmeshcount : List.take 4 (List.drop (meshq + 24) meshblk) =
      encodeLE 4 prims.length)
    (hprim32 : prims.length < 4294967296)
    (hprims : PrimitiveArrayAt m primBase primBlk prims
      abase ablk tbase tblk cbase cblk tpbase tpblk) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop5
      (if prims.all (fun p =>
          GlTF.validOptIdx p.indices nAcc &&
          GlTF.validOptIdx p.material nMat &&
          (PrimAttrValues p).all (fun v => GlTF.validIdx v nAcc) &&
          (PrimTargetValues p).all (fun vs =>
            vs.all (fun v => GlTF.validIdx v nAcc)))
       then Outcome.normal else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 8 = some (.ptr meshbase meshq) ∧
      st'.locals 0 = loc 0 ∧ st'.locals 3 = loc 3 ∧
      (∀ j, j ≠ 2 → j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 →
        st'.locals j = loc j) ∧ st'.ro = ro := by
  let cond : Expr := .bin .lt (some IntTy.u32) (.var 2)
    (.load (.int IntTy.u32) (.field (.var 8) 24))
  let set9 : Stmt := .set 9 (.index (.load .ptr (.field (.var 8) 16)) (.var 2) 120)
  let feI : Expr := .load (.int IntTy.i32) (.field (.var 9) 16)
  let feM : Expr := .load (.int IntTy.i32) (.field (.var 9) 12)
  let leA : Expr := .var 3
  let leM : Expr := .load (.int IntTy.u32) (.field (.var 0) 80)
  let iteI : Stmt := .ite (.un .lnot IntTy.i32 (.call 19 [feI, leA]))
    (.ret (some (.const (.int IntTy.i32 0)))) .skip
  let iteM : Stmt := .ite (.un .lnot IntTy.i32 (.call 19 [feM, leM]))
    (.ret (some (.const (.int IntTy.i32 0)))) .skip
  let set10 : Stmt := .set 10 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))
  let set11 : Stmt := .set 11 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))
  let attrPart : Stmt := .seq set10 Gen.tg3__indices_ok_loop2
  let targPart : Stmt := .seq set11 Gen.tg3__indices_ok_loop4
  let body : Stmt := .seq set9 (.seq iteI (.seq iteM (.seq attrPart targPart)))
  let okAt : Nat → Bool := fun i =>
    match prims[i]? with
    | some p => GlTF.validOptIdx p.indices nAcc &&
        GlTF.validOptIdx p.material nMat &&
        (PrimAttrValues p).all (fun v => GlTF.validIdx v nAcc) &&
        (PrimTargetValues p).all (fun vs => vs.all (fun v => GlTF.validIdx v nAcc))
    | none => true
  let Inv : Nat → State → Prop := fun i st =>
    st.mem = m ∧ st.locals 8 = some (.ptr meshbase meshq) ∧
      st.locals 0 = loc 0 ∧ st.locals 2 = some (.int IntTy.u32 i) ∧
      st.locals 3 = loc 3 ∧
      (∀ j, j ≠ 2 → j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 →
        st.locals j = loc j) ∧ st.ro = ro
  let Keep : State → Prop := fun st =>
    st.mem = m ∧ st.locals 8 = some (.ptr meshbase meshq) ∧
      st.locals 0 = loc 0 ∧ st.locals 3 = loc 3 ∧
      (∀ j, j ≠ 2 → j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 →
        st.locals j = loc j) ∧ st.ro = ro
  have hcond : ∀ i st, i ≤ prims.length → Inv i st →
      EvE Gen.prog st cond (boolVal (decide (i < prims.length))) := by
    intro i st hle hInv
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, h8s, h0s, h2s, h3s, hfr, hro⟩
    dsimp at hmm h8s h0s h2s h3s hfr hro
    subst mm
    have hcnt := evFieldU32 lc m rr 8 meshbase meshq meshblk h8s hmMesh 24
      prims.length hmMeshb hprim32 hmeshcount
    exact EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 2) h2s) hcnt
      (evalBin_lt_u32 i prims.length (by omega) hprim32)
  have hbodyAny : ∀ i lc rr (hilt : i < prims.length),
      lc 0 = loc 0 → lc 2 = some (.int IntTy.u32 i) →
      lc 3 = loc 3 → lc 8 = some (.ptr meshbase meshq) →
      ∃ stB, ExS Gen.prog ⟨lc, m, rr⟩ body
        (if okAt i then Outcome.normal
         else Outcome.ret (some (.int IntTy.i32 0))) stB ∧
        stB.mem = m ∧ stB.ro = rr ∧ stB.locals 0 = loc 0 ∧
        stB.locals 2 = lc 2 ∧ stB.locals 3 = loc 3 ∧
        stB.locals 8 = lc 8 ∧
        (∀ j, j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 →
          stB.locals j = lc j) := by
    intro i lc rr hilt hlc0 hlc2 hlc3 hlc8
    let p := prims[i]'hilt
    have hmeshE := evLoadPtrQ lc m rr 8 meshbase meshq meshblk hlc8 hmMesh 16
      primBase (by omega) hprimBase (hmeshptr (by omega))
    have hidx : EvE Gen.prog ⟨lc, m, rr⟩
        (.index (.load .ptr (.field (.var 8) 16)) (.var 2) 120)
        (.ptr primBase.b (primBase.o + i * 120)) := by
      simpa using evIndexPtrVar lc m rr 2 primBase.b primBase.o i primBlk
        (.load .ptr (.field (.var 8) 16)) 120 hmeshE hlc2
        (by have := hprims.hbnd i hilt; omega) hprims.hm
    have hset9 : ExS Gen.prog ⟨lc, m, rr⟩ set9 Outcome.normal
        ⟨lc.upd 9 (.ptr primBase.b (primBase.o + i * 120)), m, rr⟩ :=
      ExS.set (i := 9) (v := .ptr primBase.b (primBase.o + i * 120)) hidx
    let lcA := lc.upd 9 (.ptr primBase.b (primBase.o + i * 120))
    have hA9 : lcA 9 = some (.ptr primBase.b (primBase.o + i * 120)) := by simp [lcA, Locals.upd]
    have hA0 : lcA 0 = lc 0 := by simp [lcA, Locals.upd]
    have hA2 : lcA 2 = lc 2 := by simp [lcA, Locals.upd]
    have hA3 : lcA 3 = lc 3 := by simp [lcA, Locals.upd]
    have hA8 : lcA 8 = lc 8 := by simp [lcA, Locals.upd]
    have hFrA : ∀ j, j ≠ 9 → lcA j = lc j := by
      intro j hj; simp [lcA, Locals.upd, hj]
    have hlc3v : lc 3 = some (.int IntTy.u32 nAcc) := by rw [hlc3]; exact h3
    have hA3v : lcA 3 = some (.int IntTy.u32 nAcc) := by rw [hA3]; exact hlc3v
    have hfI : EvE Gen.prog ⟨lcA, m, rr⟩ feI
        (.int IntTy.i32 (GlTF.wrap32 p.indices)) := by
      have hp := evFieldPtr lcA m rr 9 primBase.b (primBase.o + i * 120) primBlk hA9 hprims.hm 16
        (by have := hprims.hbnd i hilt; omega)
      have h := evLoadIntAt lcA m rr _ primBase.b (primBase.o + i * 120 + 16) primBlk
        IntTy.i32 4 (GlTF.wrap32 p.indices) hp rfl hprims.hm
        (by have := hprims.hbnd i hilt; omega) (t3_w32 p.indices)
        (by simpa [p] using hprims.hind i hilt)
      simpa [feI] using h
    have hfM : EvE Gen.prog ⟨lcA, m, rr⟩ feM
        (.int IntTy.i32 (GlTF.wrap32 p.material)) := by
      have hp := evFieldPtr lcA m rr 9 primBase.b (primBase.o + i * 120) primBlk hA9 hprims.hm 12
        (by have := hprims.hbnd i hilt; omega)
      have h := evLoadIntAt lcA m rr _ primBase.b (primBase.o + i * 120 + 12) primBlk
        IntTy.i32 4 (GlTF.wrap32 p.material) hp rfl hprims.hm
        (by have := hprims.hbnd i hilt; omega) (t3_w32 p.material)
        (by simpa [p] using hprims.hmat i hilt)
      simpa [feM] using h
    have hlA : EvE Gen.prog ⟨lcA, m, rr⟩ leA (.int IntTy.u32 nAcc) :=
      EvE.var (p := Gen.prog) (s := ⟨lcA, m, rr⟩) (i := 3) hA3v
    have hlM : EvE Gen.prog ⟨lcA, m, rr⟩ leM (.int IntTy.u32 nMat) := by
      have h0A : lcA 0 = some (.ptr mp mq) := by rw [hA0]; exact hlc0.trans h0
      have h := evFieldU32 lcA m rr 0 mp mq mblk h0A hmM 80 nMat
        (by omega) hnmat32 hmatcountM
      simpa [leM] using h
    by_cases hcI : GlTF.validOptIdx p.indices nAcc = true
    · have hsI := optCheckSkip lcA m rr feI leA p.indices nAcc hnacc32 hfI hlA hcI
      by_cases hcM : GlTF.validOptIdx p.material nMat = true
      · have hsM := optCheckSkip lcA m rr feM leM p.material nMat hnmat32 hfM hlM hcM
        have hset10 : ExS Gen.prog ⟨lcA, m, rr⟩ set10 Outcome.normal
            ⟨lcA.upd 10 (.int IntTy.u32 0), m, rr⟩ :=
          ExS.set (i := 10)
            (EvE.cast (EvE.const (v := .int IntTy.i32 0)) evalCast_u32_i32_zero)
        let lcB := lcA.upd 10 (.int IntTy.u32 0)
        have hB9 : lcB 9 = some (.ptr primBase.b (primBase.o + i * 120)) := by
          rw [show lcB 9 = lcA 9 from by simp [lcB, Locals.upd]]; exact hA9
        have hB10 : lcB 10 = some (.int IntTy.u32 0) := by simp [lcB, Locals.upd]
        have hB3 : lcB 3 = some (.int IntTy.u32 nAcc) := by
          rw [show lcB 3 = lcA 3 from by simp [lcB, Locals.upd]]; exact hA3v
        obtain ⟨st1, hLoop2, hMem1, h9_1, h3_1, hFr2, hRo1⟩ :=
          indices_loop2_exs (loc := lcB) (m := m) (ro := rr)
            (pb := primBase.b) (po := primBase.o + i * 120) (pblk := primBlk)
            (abase := abase i) (ablk := ablk i)
            (vals := PrimAttrValues p) (nAcc := nAcc)
            hB9 hB3 hB10 hprims.hm
            (by have := hprims.hbnd i hilt; omega)
            (by simpa [p] using hprims.hattrptr i hilt)
            (hprims.habase i hilt)
            (by simpa [p] using hprims.hattrCount i hilt)
            (by simpa [p] using hprims.hattrLen32 i hilt)
            hnacc32 (by simpa [p] using hprims.hattrs i hilt)
        have hAttrPart : ExS Gen.prog ⟨lcA, m, rr⟩ attrPart
            (if (PrimAttrValues p).all (fun v => GlTF.validIdx v nAcc)
             then Outcome.normal else Outcome.ret (some (.int IntTy.i32 0))) st1 :=
          ExS.seq hset10 hLoop2
        have h1ro : st1.ro = rr := hRo1
        have h1mem : st1.mem = m := hMem1
        have h0_1 : st1.locals 0 = lc 0 := by
          rw [hFr2 0 (by decide)]; show lcB 0 = lc 0; simp [lcB, lcA, Locals.upd]
        have h2_1 : st1.locals 2 = lc 2 := by
          rw [hFr2 2 (by decide)]; show lcB 2 = lc 2; simp [lcB, lcA, Locals.upd]
        have h3_1v : st1.locals 3 = some (.int IntTy.u32 nAcc) := h3_1
        have h8_1 : st1.locals 8 = lc 8 := by
          rw [hFr2 8 (by decide)]; show lcB 8 = lc 8; simp [lcB, lcA, Locals.upd]
        have hFr1 : ∀ j, j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 →
            st1.locals j = lc j := by
          intro j h9 h10 _ _ _
          rw [hFr2 j (by omega)]
          show lcB j = lc j
          rw [show lcB j = lcA j from by simp [lcB, Locals.upd, h10]]
          exact hFrA j h9
        by_cases hatt : (PrimAttrValues p).all (fun v => GlTF.validIdx v nAcc) = true
        · have hAttrN : ExS Gen.prog ⟨lcA, m, rr⟩ attrPart Outcome.normal st1 := by
            simpa [hatt] using hAttrPart
          have hset11 : ExS Gen.prog st1 set11 Outcome.normal
              ⟨st1.locals.upd 11 (.int IntTy.u32 0), m, rr⟩ := by
            have h := ExS.set (p := Gen.prog) (s := st1) (i := 11)
              (EvE.cast (EvE.const (v := .int IntTy.i32 0)) evalCast_u32_i32_zero)
            simpa [set11, hMem1, hRo1] using h
          let lcC := st1.locals.upd 11 (.int IntTy.u32 0)
          have hC9 : lcC 9 = some (.ptr primBase.b (primBase.o + i * 120)) := by
            rw [show lcC 9 = st1.locals 9 from by simp [lcC, Locals.upd]]
            exact h9_1
          have hC11 : lcC 11 = some (.int IntTy.u32 0) := by simp [lcC, Locals.upd]
          have hC3 : lcC 3 = some (.int IntTy.u32 nAcc) := by
            rw [show lcC 3 = st1.locals 3 from by simp [lcC, Locals.upd]]
            exact h3_1v
          obtain ⟨st2, hLoop4, hMem2, h9_2, h3_2, hFr4, hRo2⟩ :=
            indices_loop4_mixed_exs (loc := lcC) (m := m) (ro := rr)
              (pb := primBase.b) (po := primBase.o + i * 120) (pblk := primBlk)
              (tbase := tbase i) (tblk := tblk i)
              (cbase := cbase i) (cblk := cblk i)
              (tpbase := fun j => tpbase i j) (tpblk := fun j => tpblk i j)
              (vals := PrimTargetValues p) (nAcc := nAcc)
              hC9 hC11 hC3 hprims.hm
              (by have := hprims.hbnd i hilt; omega)
              (by simpa [p] using hprims.htptr i hilt)
              (by simpa [p] using hprims.hcptr i hilt)
              (by simpa [p] using hprims.htcount i hilt)
              (hprims.htbase i hilt) (hprims.htblk i hilt)
              (fun j hj => by simpa [p] using hprims.htbnd i hilt j hj)
              (hprims.hcbase i hilt) (hprims.hcblk i hilt)
              (hprims.hcounts i hilt)
              (fun j hj => hprims.hslot i hilt j hj)
              (fun j hj => hprims.hlen32 i hilt j hj)
              (hprims.htcnt32 i hilt) hnacc32
          have hTargPart : ExS Gen.prog st1 targPart
              (if (PrimTargetValues p).all (fun vs =>
                    vs.all (fun v => GlTF.validIdx v nAcc))
               then Outcome.normal else Outcome.ret (some (.int IntTy.i32 0))) st2 :=
            ExS.seq hset11 hLoop4
          have h0_2 : st2.locals 0 = lc 0 := by
            rw [hFr4 0 (by decide) (by decide) (by decide)]
            show lcC 0 = lc 0
            rw [show lcC 0 = st1.locals 0 from by simp [lcC, Locals.upd]]
            exact h0_1
          have h2_2 : st2.locals 2 = lc 2 := by
            rw [hFr4 2 (by decide) (by decide) (by decide)]
            show lcC 2 = lc 2
            rw [show lcC 2 = st1.locals 2 from by simp [lcC, Locals.upd]]
            exact h2_1
          have h3_2' : st2.locals 3 = loc 3 := by
            rw [hFr4 3 (by decide) (by decide) (by decide)]
            show lcC 3 = loc 3
            rw [show lcC 3 = st1.locals 3 from by simp [lcC, Locals.upd]]
            rw [h3_1v]; exact h3.symm
          have h8_2 : st2.locals 8 = lc 8 := by
            rw [hFr4 8 (by decide) (by decide) (by decide)]
            show lcC 8 = lc 8
            rw [show lcC 8 = st1.locals 8 from by simp [lcC, Locals.upd]]
            exact h8_1
          have hFr2' : ∀ j, j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 →
              st2.locals j = lc j := by
            intro j h9 h10 h11 h12 h13
            rw [hFr4 j (by omega) (by omega) (by omega)]
            show lcC j = lc j
            rw [show lcC j = st1.locals j from by simp [lcC, Locals.upd, h11]]
            exact hFr1 j h9 h10 h11 h12 h13
          by_cases htarg : (PrimTargetValues p).all (fun vs =>
                vs.all (fun v => GlTF.validIdx v nAcc)) = true
          · have hTargN : ExS Gen.prog st1 targPart Outcome.normal st2 := by
              simpa [htarg] using hTargPart
            have hRest : ExS Gen.prog ⟨lcA, m, rr⟩
                (.seq iteM (.seq attrPart targPart)) Outcome.normal st2 :=
              ExS.seq hsM (ExS.seq hAttrN hTargN)
            have hBody : ExS Gen.prog ⟨lc, m, rr⟩ body Outcome.normal st2 :=
              ExS.seq hset9 (ExS.seq hsI hRest)
            have hokT : okAt i = true := by
              simp [okAt, List.getElem?_eq_getElem hilt, p, hcI, hcM, hatt, htarg]
            exact ⟨st2, by simpa [hokT] using hBody, hMem2, hRo2,
              h0_2.trans hlc0, h2_2, h3_2', h8_2, hFr2'⟩
          · have htargF := Bool.eq_false_iff.mpr htarg
            have hTargR : ExS Gen.prog st1 targPart
                (Outcome.ret (some (.int IntTy.i32 0))) st2 := by
              simpa [htargF] using hTargPart
            have hRest : ExS Gen.prog ⟨lcA, m, rr⟩
                (.seq iteM (.seq attrPart targPart))
                (Outcome.ret (some (.int IntTy.i32 0))) st2 :=
              ExS.seq hsM (ExS.seq hAttrN hTargR)
            have hBody : ExS Gen.prog ⟨lc, m, rr⟩ body
                (Outcome.ret (some (.int IntTy.i32 0))) st2 :=
              ExS.seq hset9 (ExS.seq hsI hRest)
            have hokF : okAt i = false := by
              simp [okAt, List.getElem?_eq_getElem hilt, p, hcI, hcM, hatt, htargF]
            exact ⟨st2, by simpa [hokF] using hBody, hMem2, hRo2,
              h0_2.trans hlc0, h2_2, h3_2', h8_2, hFr2'⟩
        · have hattF := Bool.eq_false_iff.mpr hatt
          have hAttrR : ExS Gen.prog ⟨lcA, m, rr⟩ attrPart
              (Outcome.ret (some (.int IntTy.i32 0))) st1 := by
            simpa [hattF] using hAttrPart
          have hRest : ExS Gen.prog ⟨lcA, m, rr⟩
              (.seq iteM (.seq attrPart targPart))
              (Outcome.ret (some (.int IntTy.i32 0))) st1 :=
            ExS.seq hsM (ExS.seq_ret hAttrR)
          have hBody : ExS Gen.prog ⟨lc, m, rr⟩ body
              (Outcome.ret (some (.int IntTy.i32 0))) st1 :=
            ExS.seq hset9 (ExS.seq hsI hRest)
          have hokF : okAt i = false := by
            simp [okAt, List.getElem?_eq_getElem hilt, p, hcI, hcM, hattF]
          refine ⟨st1, by simpa [hokF] using hBody, h1mem, h1ro,
            h0_1.trans hlc0, h2_1, h3_1v.trans h3.symm, h8_1, hFr1⟩
      · have hcMF := Bool.eq_false_iff.mpr hcM
        have hdM := optCheckRet lcA m rr feM leM p.material nMat hnmat32 hfM hlM hcMF
        have hRest : ExS Gen.prog ⟨lcA, m, rr⟩
            (.seq iteM (.seq attrPart targPart))
            (Outcome.ret (some (.int IntTy.i32 0))) ⟨lcA, m, rr⟩ :=
          ExS.seq_ret hdM
        have hBody : ExS Gen.prog ⟨lc, m, rr⟩ body
            (Outcome.ret (some (.int IntTy.i32 0))) ⟨lcA, m, rr⟩ :=
          ExS.seq hset9 (ExS.seq hsI hRest)
        have hokF : okAt i = false := by
          simp [okAt, List.getElem?_eq_getElem hilt, p, hcI, hcMF]
        exact ⟨⟨lcA, m, rr⟩, by simpa [hokF] using hBody, rfl, rfl,
          by show lcA 0 = loc 0; rw [hA0]; exact hlc0, hA2,
          by show lcA 3 = loc 3; rw [hA3]; exact hlc3, hA8,
          fun j h9 _ _ _ _ => hFrA j h9⟩
    · have hcIF := Bool.eq_false_iff.mpr hcI
      have hdI := optCheckRet lcA m rr feI leA p.indices nAcc hnacc32 hfI hlA hcIF
      have hRest : ExS Gen.prog ⟨lcA, m, rr⟩
          (.seq iteI (.seq iteM (.seq attrPart targPart)))
          (Outcome.ret (some (.int IntTy.i32 0))) ⟨lcA, m, rr⟩ :=
        ExS.seq_ret hdI
      have hBody : ExS Gen.prog ⟨lc, m, rr⟩ body
          (Outcome.ret (some (.int IntTy.i32 0))) ⟨lcA, m, rr⟩ :=
        ExS.seq hset9 hRest
      have hokF : okAt i = false := by
        simp [okAt, List.getElem?_eq_getElem hilt, p, hcIF]
      exact ⟨⟨lcA, m, rr⟩, by simpa [hokF] using hBody, rfl, rfl,
        by show lcA 0 = loc 0; rw [hA0]; exact hlc0, hA2,
        by show lcA 3 = loc 3; rw [hA3]; exact hlc3, hA8,
        fun j h9 _ _ _ _ => hFrA j h9⟩
  have hok : ∀ i st, i < prims.length → Inv i st → okAt i = true →
      ∃ stB stS, ExS Gen.prog st body Outcome.normal stB ∧
        ExS Gen.prog stB (incStmt 2) Outcome.normal stS ∧ Inv (i + 1) stS := by
    intro i st hilt hInv hOk
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, h8s, h0s, h2s, h3s, hfr, hro⟩
    dsimp at hmm h8s h0s h2s h3s hfr hro
    subst mm
    obtain ⟨stB, hb, hMemB, hRoB, h0B, h2B, h3B, h8B, hFrB⟩ :=
      hbodyAny i lc rr hilt h0s h2s h3s h8s
    have hbN : ExS Gen.prog ⟨lc, m, rr⟩ body Outcome.normal stB := by
      simpa [hOk] using hb
    cases stB with
    | mk lcB mmB rrB =>
      dsimp at hMemB hRoB h0B h2B h3B h8B hFrB
      subst mmB
      subst rrB
      have h2v : lcB 2 = some (.int IntTy.u32 i) := by rw [h2B]; exact h2s
      have hstep := incStep_exs 2 lcB m rr i (by omega) (by omega) h2v
      refine ⟨⟨lcB, m, rr⟩, ⟨lcB.upd 2 (.int IntTy.u32 (i + 1)), m, rr⟩,
        hbN, hstep, ?_⟩
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, hro⟩
      · show (lcB.upd 2 (.int IntTy.u32 (i + 1))) 8 = some (.ptr meshbase meshq)
        rw [show (lcB.upd 2 (.int IntTy.u32 (i + 1))) 8 = lcB 8 from by simp [Locals.upd]]
        rw [h8B]; exact h8s
      · show (lcB.upd 2 (.int IntTy.u32 (i + 1))) 0 = loc 0
        rw [show (lcB.upd 2 (.int IntTy.u32 (i + 1))) 0 = lcB 0 from by simp [Locals.upd]]
        exact h0B
      · simp [Locals.upd]
      · show (lcB.upd 2 (.int IntTy.u32 (i + 1))) 3 = loc 3
        rw [show (lcB.upd 2 (.int IntTy.u32 (i + 1))) 3 = lcB 3 from by simp [Locals.upd]]
        exact h3B
      · intro j hj2 hj9 hj10 hj11 hj12 hj13
        show (lcB.upd 2 (.int IntTy.u32 (i + 1))) j = loc j
        rw [show (lcB.upd 2 (.int IntTy.u32 (i + 1))) j = lcB j from by
          simp [Locals.upd, hj2]]
        rw [hFrB j hj9 hj10 hj11 hj12 hj13]
        exact hfr j hj2 hj9 hj10 hj11 hj12 hj13
  have hfail : ∀ i st, i < prims.length → Inv i st → okAt i = false →
      ∃ stF, ExS Gen.prog st body
        (Outcome.ret (some (.int IntTy.i32 0))) stF ∧ Keep stF := by
    intro i st hilt hInv hOkF
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, h8s, h0s, h2s, h3s, hfr, hro⟩
    dsimp at hmm h8s h0s h2s h3s hfr hro
    subst mm
    obtain ⟨stB, hb, hMemB, hRoB, h0B, h2B, h3B, h8B, hFrB⟩ :=
      hbodyAny i lc rr hilt h0s h2s h3s h8s
    have hbR : ExS Gen.prog ⟨lc, m, rr⟩ body
        (Outcome.ret (some (.int IntTy.i32 0))) stB := by
      simpa [hOkF] using hb
    refine ⟨stB, hbR, hMemB, h8B.trans h8s, h0B, h3B, ?_, hRoB.trans hro⟩
    intro j hj2 hj9 hj10 hj11 hj12 hj13
    rw [hFrB j hj9 hj10 hj11 hj12 hj13]
    exact hfr j hj2 hj9 hj10 hj11 hj12 hj13
  have hkeep : ∀ i st, Inv i st → Keep st := by
    intro i st hInv
    exact ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.2.1, hInv.2.2.2.2.2.1,
      hInv.2.2.2.2.2.2⟩
  have hloop := loop_exs_gen Gen.prog prims.length cond body (incStmt 2)
    okAt Inv Keep hcond hok hfail hkeep 0 ⟨loc, m, ro⟩ (by omega)
    ⟨rfl, h8, rfl, h2, rfl, fun j _ _ _ _ _ _ => rfl, rfl⟩
  obtain ⟨st', hL, hKeep⟩ := hloop
  have hrange : okRange okAt prims.length 0 =
      prims.all (fun p =>
        GlTF.validOptIdx p.indices nAcc &&
        GlTF.validOptIdx p.material nMat &&
        (PrimAttrValues p).all (fun v => GlTF.validIdx v nAcc) &&
        (PrimTargetValues p).all (fun vs => vs.all (fun v => GlTF.validIdx v nAcc))) := by
    apply okRange_all
    intro i hi
    simp [okAt, List.getElem?_eq_getElem hi]
  refine ⟨st', ?_, hKeep.1, hKeep.2.1, hKeep.2.2.1, hKeep.2.2.2.1,
    hKeep.2.2.2.2.1, hKeep.2.2.2.2.2⟩
  have hloopEq : Gen.tg3__indices_ok_loop5 =
      .loop (.ite cond body .brk) (incStmt 2) := by
    dsimp [cond, body, set9, iteI, iteM, set10, set11, attrPart, targPart,
      feI, feM, leA, leM, incStmt]; rfl
  rw [hloopEq]
  simpa [hrange] using hL

structure MeshIdxArrayAt (m : Mem) (base : Loc) (blk : Block)
    (meshes : List Mesh)
    (pbase : Nat → Loc) (pblk : Nat → Block)
    (abase : Nat → Nat → Loc) (ablk : Nat → Nat → Block)
    (tbase : Nat → Nat → Loc) (tblk : Nat → Nat → Block)
    (cbase : Nat → Nat → Loc) (cblk : Nat → Nat → Block)
    (tpbase : Nat → Nat → Nat → Loc)
    (tpblk : Nat → Nat → Nat → Block) : Prop where
  hm : m base.b = some blk
  hbnd : ∀ i (hi : i < meshes.length), base.o + i * 120 + 28 ≤ blk.length
  hptr : ∀ i (hi : i < meshes.length),
    0 < meshes[i].primitives.length → List.take 8 (List.drop (base.o + i * 120 + 16) blk) =
      encodeLE 8 (ptrPack (.ptr (pbase i).b (pbase i).o))
  hpbase : ∀ i (hi : i < meshes.length), (pbase i).Ok
  hcount : ∀ i (hi : i < meshes.length),
    List.take 4 (List.drop (base.o + i * 120 + 24) blk) =
      encodeLE 4 meshes[i].primitives.length
  hlen32 : ∀ i (hi : i < meshes.length), meshes[i].primitives.length < 4294967296
  hprims : ∀ i (hi : i < meshes.length),
    PrimitiveArrayAt m (pbase i) (pblk i) meshes[i].primitives
      (abase i) (ablk i) (tbase i) (tblk i) (cbase i) (cblk i)
      (tpbase i) (tpblk i)

theorem indices_loop6_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block)
    (meshbase : Loc) (meshblk : Block)
    (meshes : List Mesh)
    (pbase : Nat → Loc) (pblk : Nat → Block)
    (abase : Nat → Nat → Loc) (ablk : Nat → Nat → Block)
    (tbase : Nat → Nat → Loc) (tblk : Nat → Nat → Block)
    (cbase : Nat → Nat → Loc) (cblk : Nat → Nat → Block)
    (tpbase : Nat → Nat → Nat → Loc)
    (tpblk : Nat → Nat → Nat → Block)
    (mo : Model) (nAcc nMat : Nat)
    (h0 : loc 0 = some (.ptr mp mq))
    (h1 : loc 1 = some (.int IntTy.u32 0))
    (h3 : loc 3 = some (.int IntTy.u32 nAcc))
    (hmM : m mp = some mblk) (hmMb : mq + 100 ≤ mblk.length)
    (hnacc32 : nAcc < 4294967296) (hnmat32 : nMat < 4294967296)
    (hmatM : List.take 4 (List.drop (mq + 80) mblk) = encodeLE 4 nMat)
    (hmeshptr : 0 < meshes.length → List.take 8 (List.drop (mq + 88) mblk) =
      encodeLE 8 (ptrPack (.ptr meshbase.b meshbase.o)))
    (hmeshbase : meshbase.Ok)
    (hmeshcount : List.take 4 (List.drop (mq + 96) mblk) =
      encodeLE 4 meshes.length)
    (hmesh32 : meshes.length < 4294967296)
    (hmeshes : MeshIdxArrayAt m meshbase meshblk meshes
      pbase pblk abase ablk tbase tblk cbase cblk tpbase tpblk) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__indices_ok_loop6
      (if meshes.all (fun me =>
          me.primitives.all (fun p =>
            GlTF.validOptIdx p.indices nAcc &&
            GlTF.validOptIdx p.material nMat &&
            (PrimAttrValues p).all (fun v => GlTF.validIdx v nAcc) &&
            (PrimTargetValues p).all (fun vs =>
              vs.all (fun v => GlTF.validIdx v nAcc))))
       then Outcome.normal else Outcome.ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 0 = loc 0 ∧
      (∀ j, j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 12 →
        j ≠ 13 → st'.locals j = loc j) := by
  let cond : Expr := .bin .lt (some IntTy.u32) (.var 1)
    (.load (.int IntTy.u32) (.field (.var 0) 96))
  let set8 : Stmt := .set 8 (.index (.load .ptr (.field (.var 0) 88)) (.var 1) 120)
  let set2 : Stmt := .set 2 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))
  let body : Stmt := .seq set8 (.seq set2 Gen.tg3__indices_ok_loop5)
  let okAt : Nat → Bool := fun i =>
    match meshes[i]? with
    | some me => me.primitives.all (fun p =>
        GlTF.validOptIdx p.indices nAcc &&
        GlTF.validOptIdx p.material nMat &&
        (PrimAttrValues p).all (fun v => GlTF.validIdx v nAcc) &&
        (PrimTargetValues p).all (fun vs => vs.all (fun v => GlTF.validIdx v nAcc)))
    | none => true
  let Inv : Nat → State → Prop := fun i st =>
    st.mem = m ∧ st.locals 0 = some (.ptr mp mq) ∧
      st.locals 1 = some (.int IntTy.u32 i) ∧
      st.locals 3 = some (.int IntTy.u32 nAcc) ∧
      (∀ j, j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 12 →
        j ≠ 13 → st.locals j = loc j) ∧ st.ro = ro
  let Keep : State → Prop := fun st =>
    st.mem = m ∧ st.locals 0 = some (.ptr mp mq) ∧
      (∀ j, j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 12 →
        j ≠ 13 → st.locals j = loc j) ∧ st.ro = ro
  have hcond : ∀ i st, i ≤ meshes.length → Inv i st →
      EvE Gen.prog st cond (boolVal (decide (i < meshes.length))) := by
    intro i st hle hInv
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, h0s, h1s, h3s, hfr, hro⟩
    dsimp at hmm h0s h1s h3s hfr hro
    subst mm
    have hcnt := evFieldU32 lc m rr 0 mp mq mblk h0s hmM 96 meshes.length
      hmMb hmesh32 hmeshcount
    exact EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, rr⟩) (i := 1) h1s) hcnt
      (evalBin_lt_u32 i meshes.length (by omega) hmesh32)
  have hbodyAny : ∀ i lc rr (hilt : i < meshes.length),
      lc 0 = some (.ptr mp mq) → lc 1 = some (.int IntTy.u32 i) →
      lc 3 = some (.int IntTy.u32 nAcc) →
      ∃ stB, ExS Gen.prog ⟨lc, m, rr⟩ body
        (if okAt i then Outcome.normal
         else Outcome.ret (some (.int IntTy.i32 0))) stB ∧
        stB.mem = m ∧ stB.ro = rr ∧ stB.locals 0 = lc 0 ∧
        stB.locals 1 = lc 1 ∧ stB.locals 3 = lc 3 ∧
        (∀ j, j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 12 →
          j ≠ 13 → stB.locals j = lc j) := by
    intro i lc rr hilt hlc0 hlc1 hlc3
    let me := meshes[i]'hilt
    have hbase := evLoadPtrQ lc m rr 0 mp mq mblk hlc0 hmM 88 meshbase
      (by omega) hmeshbase (hmeshptr (by omega))
    have hidx : EvE Gen.prog ⟨lc, m, rr⟩
        (.index (.load .ptr (.field (.var 0) 88)) (.var 1) 120)
        (.ptr meshbase.b (meshbase.o + i * 120)) := by
      simpa using evIndexPtrVar lc m rr 1 meshbase.b meshbase.o i meshblk
        (.load .ptr (.field (.var 0) 88)) 120 hbase hlc1
        (by have := hmeshes.hbnd i hilt; omega) hmeshes.hm
    have hset8 : ExS Gen.prog ⟨lc, m, rr⟩ set8 Outcome.normal
        ⟨lc.upd 8 (.ptr meshbase.b (meshbase.o + i * 120)), m, rr⟩ :=
      ExS.set (i := 8) (v := .ptr meshbase.b (meshbase.o + i * 120)) hidx
    let lcA := lc.upd 8 (.ptr meshbase.b (meshbase.o + i * 120))
    have hA0 : lcA 0 = lc 0 := by simp [lcA, Locals.upd]
    have hA1 : lcA 1 = lc 1 := by simp [lcA, Locals.upd]
    have hA3 : lcA 3 = lc 3 := by simp [lcA, Locals.upd]
    have hA8 : lcA 8 = some (.ptr meshbase.b (meshbase.o + i * 120)) := by simp [lcA, Locals.upd]
    have hset2 : ExS Gen.prog ⟨lcA, m, rr⟩ set2 Outcome.normal
        ⟨lcA.upd 2 (.int IntTy.u32 0), m, rr⟩ :=
      ExS.set (i := 2)
        (EvE.cast (EvE.const (v := .int IntTy.i32 0)) evalCast_u32_i32_zero)
    let lcB := lcA.upd 2 (.int IntTy.u32 0)
    have hB0 : lcB 0 = some (.ptr mp mq) := by
      rw [show lcB 0 = lcA 0 from by simp [lcB, Locals.upd]]
      rw [hA0]; exact hlc0
    have hB1 : lcB 1 = some (.int IntTy.u32 i) := by
      rw [show lcB 1 = lcA 1 from by simp [lcB, Locals.upd]]
      rw [hA1]; exact hlc1
    have hB2 : lcB 2 = some (.int IntTy.u32 0) := by simp [lcB, Locals.upd]
    have hB3 : lcB 3 = some (.int IntTy.u32 nAcc) := by
      rw [show lcB 3 = lcA 3 from by simp [lcB, Locals.upd]]
      rw [hA3]; exact hlc3
    have hB8 : lcB 8 = some (.ptr meshbase.b (meshbase.o + i * 120)) := by
      rw [show lcB 8 = lcA 8 from by simp [lcB, Locals.upd]]
      exact hA8
    obtain ⟨stI, hLoop5, hMemI, h8I, h0I, h3I, hFrI, hRoI⟩ :=
      indices_loop5_exs (loc := lcB) (m := m) (ro := rr)
        (mp := mp) (mq := mq) (mblk := mblk)
        (meshbase := meshbase.b) (meshq := meshbase.o + i * 120) (meshblk := meshblk)
        (primBase := pbase i) (primBlk := pblk i)
        (prims := me.primitives)
        (abase := abase i) (ablk := ablk i)
        (tbase := tbase i) (tblk := tblk i)
        (cbase := cbase i) (cblk := cblk i)
        (tpbase := tpbase i) (tpblk := tpblk i)
        (nAcc := nAcc) (nMat := nMat)
        hB0 hB2 hB3 hB8 hmM (by omega) hmatM hnmat32 hnacc32
        hmeshes.hm (by have := hmeshes.hbnd i hilt; omega)
        (by simpa [me] using hmeshes.hptr i hilt)
        (hmeshes.hpbase i hilt)
        (by simpa [me] using hmeshes.hcount i hilt)
        (by simpa [me] using hmeshes.hlen32 i hilt)
        (by simpa [me] using hmeshes.hprims i hilt)
    have h0_2 : stI.locals 0 = lc 0 := by
      rw [h0I]
      show lcB 0 = lc 0
      rw [show lcB 0 = lcA 0 from by simp [lcB, Locals.upd]]
      rw [hA0]
    have h1_2 : stI.locals 1 = lc 1 := by
      rw [hFrI 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      show lcB 1 = lc 1
      rw [show lcB 1 = lcA 1 from by simp [lcB, Locals.upd]]
      rw [hA1]
    have h3_2 : stI.locals 3 = lc 3 := by
      rw [h3I]
      show lcB 3 = lc 3
      rw [show lcB 3 = lcA 3 from by simp [lcB, Locals.upd]]
      rw [hA3]
    have hFr2 : ∀ j, j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 12 →
        j ≠ 13 → stI.locals j = lc j := by
      intro j h2 h8 h9 h10 h11 h12 h13
      rw [hFrI j h2 h9 h10 h11 h12 h13]
      show lcB j = lc j
      rw [show lcB j = lcA j from by simp [lcB, Locals.upd, h2]]
      rw [show lcA j = lc j from by simp [lcA, Locals.upd, h8]]
    have hwhole : ExS Gen.prog ⟨lc, m, rr⟩ body
        (if me.primitives.all (fun p =>
            GlTF.validOptIdx p.indices nAcc &&
            GlTF.validOptIdx p.material nMat &&
            (PrimAttrValues p).all (fun v => GlTF.validIdx v nAcc) &&
            (PrimTargetValues p).all (fun vs => vs.all (fun v => GlTF.validIdx v nAcc)))
         then Outcome.normal else Outcome.ret (some (.int IntTy.i32 0))) stI :=
      ExS.seq hset8 (ExS.seq hset2 hLoop5)
    by_cases hm : me.primitives.all (fun p =>
        GlTF.validOptIdx p.indices nAcc &&
        GlTF.validOptIdx p.material nMat &&
        (PrimAttrValues p).all (fun v => GlTF.validIdx v nAcc) &&
        (PrimTargetValues p).all (fun vs => vs.all (fun v => GlTF.validIdx v nAcc))) = true
    · have hokT : okAt i = true := by
        simp only [okAt]
        rw [List.getElem?_eq_getElem hilt]
        exact hm
      exact ⟨stI, by simpa [hokT, hm] using hwhole, hMemI, hRoI, h0_2, h1_2, h3_2, hFr2⟩
    · have hmF := Bool.eq_false_iff.mpr hm
      have hokF : okAt i = false := by
        simp only [okAt]
        rw [List.getElem?_eq_getElem hilt]
        exact hmF
      exact ⟨stI, by simpa [hokF, hmF] using hwhole, hMemI, hRoI, h0_2, h1_2, h3_2, hFr2⟩
  have hok : ∀ i st, i < meshes.length → Inv i st → okAt i = true →
      ∃ stB stS, ExS Gen.prog st body Outcome.normal stB ∧
        ExS Gen.prog stB (incStmt 1) Outcome.normal stS ∧ Inv (i + 1) stS := by
    intro i st hilt hInv hOk
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, h0s, h1s, h3s, hfr, hro⟩
    dsimp at hmm h0s h1s h3s hfr hro
    subst mm
    obtain ⟨stB, hb, hMemB, hRoB, h0B, h1B, h3B, hFrB⟩ :=
      hbodyAny i lc rr hilt h0s h1s h3s
    have hbN : ExS Gen.prog ⟨lc, m, rr⟩ body Outcome.normal stB := by
      simpa [hOk] using hb
    cases stB with
    | mk lcB mmB rrB =>
      dsimp at hMemB hRoB h0B h1B h3B hFrB
      subst mmB
      subst rrB
      have h1v : lcB 1 = some (.int IntTy.u32 i) := by rw [h1B]; exact h1s
      have hstep := incStep_exs 1 lcB m rr i (by omega) (by omega) h1v
      refine ⟨⟨lcB, m, rr⟩, ⟨lcB.upd 1 (.int IntTy.u32 (i + 1)), m, rr⟩,
        hbN, hstep, ?_⟩
      refine ⟨rfl, ?_, ?_, ?_, ?_, hro⟩
      · show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 0 = some (.ptr mp mq)
        rw [show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 0 = lcB 0 from by simp [Locals.upd]]
        rw [h0B]; exact h0s
      · simp [Locals.upd]
      · show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 3 = some (.int IntTy.u32 nAcc)
        rw [show (lcB.upd 1 (.int IntTy.u32 (i + 1))) 3 = lcB 3 from by simp [Locals.upd]]
        rw [h3B]; exact h3s
      · intro j hj1 hj2 hj8 hj9 hj10 hj11 hj12 hj13
        show (lcB.upd 1 (.int IntTy.u32 (i + 1))) j = loc j
        rw [show (lcB.upd 1 (.int IntTy.u32 (i + 1))) j = lcB j from by
          simp [Locals.upd, hj1]]
        rw [hFrB j hj2 hj8 hj9 hj10 hj11 hj12 hj13]
        exact hfr j hj1 hj2 hj8 hj9 hj10 hj11 hj12 hj13
  have hfail : ∀ i st, i < meshes.length → Inv i st → okAt i = false →
      ∃ stF, ExS Gen.prog st body
        (Outcome.ret (some (.int IntTy.i32 0))) stF ∧ Keep stF := by
    intro i st hilt hInv hOkF
    rcases st with ⟨lc, mm, rr⟩
    rcases hInv with ⟨hmm, h0s, h1s, h3s, hfr, hro⟩
    dsimp at hmm h0s h1s h3s hfr hro
    subst mm
    obtain ⟨stB, hb, hMemB, hRoB, h0B, h1B, h3B, hFrB⟩ :=
      hbodyAny i lc rr hilt h0s h1s h3s
    have hbR : ExS Gen.prog ⟨lc, m, rr⟩ body
        (Outcome.ret (some (.int IntTy.i32 0))) stB := by
      simpa [hOkF] using hb
    refine ⟨stB, hbR, hMemB, h0B.trans h0s, ?_, hRoB.trans hro⟩
    intro j hj1 hj2 hj8 hj9 hj10 hj11 hj12 hj13
    rw [hFrB j hj2 hj8 hj9 hj10 hj11 hj12 hj13]
    exact hfr j hj1 hj2 hj8 hj9 hj10 hj11 hj12 hj13
  have hkeep : ∀ i st, Inv i st → Keep st := by
    intro i st hInv
    exact ⟨hInv.1, hInv.2.1, hInv.2.2.2.2.1, hInv.2.2.2.2.2⟩
  have hloop := loop_exs_gen Gen.prog meshes.length cond body (incStmt 1)
    okAt Inv Keep hcond hok hfail hkeep 0 ⟨loc, m, ro⟩ (by omega)
    ⟨rfl, h0, h1, h3, fun j _ _ _ _ _ _ _ _ => rfl, rfl⟩
  obtain ⟨st', hL, hKeep⟩ := hloop
  have hrange : okRange okAt meshes.length 0 =
      meshes.all (fun me =>
        me.primitives.all (fun p =>
          GlTF.validOptIdx p.indices nAcc &&
          GlTF.validOptIdx p.material nMat &&
          (PrimAttrValues p).all (fun v => GlTF.validIdx v nAcc) &&
          (PrimTargetValues p).all (fun vs =>
            vs.all (fun v => GlTF.validIdx v nAcc)))) := by
    apply okRange_all
    intro i hi
    simp [okAt, List.getElem?_eq_getElem hi]
  refine ⟨st', ?_, hKeep.1, hKeep.2.1.trans h0.symm, hKeep.2.2.1⟩
  have hloopEq : Gen.tg3__indices_ok_loop6 =
      .loop (.ite cond body .brk) (incStmt 1) := by
    dsimp [cond, body, set8, set2, incStmt]; rfl
  rw [hloopEq]
  simpa [hrange] using hL

end GlTF.C.Proofs

