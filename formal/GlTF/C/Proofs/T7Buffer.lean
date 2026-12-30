import GlTF.C.Proofs.T7Tree

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 2000000

/-- The stringifier stores both fields in the same block. The intermediate
    state records the pointer update before the capacity store. -/
def BufferGrowPost (m out : Mem) (pp po co : Nat) (oldptr : Val)
    (oldBytes newBytes nc : Nat) (res : Val) : Prop :=
  (res = .int IntTy.i32 0 ∧ out = m) ∨
  ∃ mid blk, res = .int IntTy.i32 1 ∧ mid pp = some blk ∧
    out = mid.upd pp (splice blk co (encodeLE 8 nc)) ∧
    ReservePost m mid pp po oldptr oldBytes newBytes res

private theorem buffer_tail
    (lc : Locals) (m : Mem) (pp po co es needed cap nc : Nat) (pblk : Block)
    (oldptr : Val)
    (h0 : lc 1 = some (.ptr pp po))
    (h1 : lc 2 = some (.int IntTy.u64 es))
    (hp : lc 0 = some .null) (hc : lc 4 = some (.ptr pp co))
    (hcf : Fld pblk co cap) (hco : co + 8 ≤ pblk.length)
    (h8 : lc 7 = some (.int IntTy.u64 nc))
    (hm : m pp = some pblk)
    (hpo : po + 8 ≤ pblk.length)
    (hptr : Fld pblk po (ptrPack oldptr))
    (hes : es < 18446744073709551616)
    (hcap : cap < 18446744073709551616)
    (holdmul : es * cap < 18446744073709551616)
    (hold : oldptr = .null ∨ ∃ ob oblk, oldptr = .ptr ob 0 ∧ ob < 4294967295 ∧
      m ob = some oblk ∧ es * cap ≤ oblk.length ∧ pp ≠ ob ∧ ob ≠ allocMetaBlockId)
    (hppmeta : pp ≠ allocMetaBlockId)
    (hcaple : cap ≤ needed)
    (hnc : needed ≤ nc)
    (hnc2 : nc < 18446744073709551616)
    (hnewlt : es * nc < 18446744073709551616) :
    ∃ lc' res m',
      ExS Gen.prog ⟨lc, m, false⟩
        (.seq rpLoadPtr (.seq rpSetOld (.seq rpSetNew
          (.seq (.ite (.var 0) (.seq rpSetDelta (.seq rpMaxChk rpBudChk)) .skip)
            (.seq rpAlloc (.seq rpNullChk (.seq rpCopy (.seq rpFree
              (.seq rpAllocUpd (.seq rpStorePtr (.seq rpStoreCap rbRet1)))))))))))
        (.ret (some res)) ⟨lc', m', false⟩ ∧
      lc' 7 = some (.int IntTy.u64 nc) ∧
      BufferGrowPost m m' pp po co oldptr (es * cap) (es * nc) nc res := by
  let l4 := lc.upd 5 oldptr
  have h4 : l4 5 = some oldptr := by simp [l4]
  have hloadOld : ExS Gen.prog ⟨lc, m, false⟩ rpLoadPtr .normal ⟨l4, m, false⟩ := by
    rcases hold with hnull | ⟨ob, oblk, hptrval, hob, hm_ob, -, -, -⟩
    · subst hnull
      have hload := evLoadNullAt (rr := false)
        (e := (.var 1)) (b := pp) (o := po) (blk := pblk)
        (evVarAt (ro := false) h0) hm hptr
      exact ExS.set hload
    · subst hptrval
      have hload := evLoadPtrK (rr := false)
        (e := (.var 1)) (b := pp) (o := po) (blk := pblk)
        (pb := ob) (k := 0)
        (evVarAt (ro := false) h0) hm hptr hob (by decide)
      exact ExS.set hload
  have h1'' : l4 2 = some (.int IntTy.u64 es) := by simp [l4, h1]
  have h3'' : l4 4 = some (.ptr pp co) := by simp [l4, hc]
  have h8' : l4 7 = some (.int IntTy.u64 nc) := by simp [l4, h8]
  -- old_bytes
  let l6 := l4.upd 8 (.int IntTy.u64 (es * cap))
  have hsetOld : ExS Gen.prog ⟨l4, m, false⟩ rpSetOld .normal ⟨l6, m, false⟩ := by
    have hmul := EvE.bin (p := Gen.prog) (s := ⟨l4, m, false⟩)
      (evVarAt h1'') (evLoadFld (evVarAt h3'') hm hcf) (evalBin_mul_u64 es cap hes hcap)
    have hmul' : EvE Gen.prog ⟨l4, m, false⟩
        (.bin .mul (some IntTy.u64) (.var 2) (.load (.int IntTy.u64) (.var 4)))
        (.int IntTy.u64 (es * cap)) := by
      simpa [Nat.mod_eq_of_lt holdmul] using hmul
    exact ExS.set hmul'
  have h6 : l6 8 = some (.int IntTy.u64 (es * cap)) := by simp [l6]
  -- new_bytes
  have h1l6 : l6 2 = some (.int IntTy.u64 es) := by simp [l6, l4, Locals.upd, h1]
  have h8l6 : l6 7 = some (.int IntTy.u64 nc) := by simp [l6, l4, Locals.upd, h8]
  let l7 := l6.upd 9 (.int IntTy.u64 (es * nc))
  have hsetNew : ExS Gen.prog ⟨l6, m, false⟩ rpSetNew .normal ⟨l7, m, false⟩ := by
    have hmul := EvE.bin (p := Gen.prog) (s := ⟨l6, m, false⟩)
      (evVarAt h1l6) (evVarAt h8l6) (evalBin_mul_u64 es nc hes hnc2)
    have hmul' : EvE Gen.prog ⟨l6, m, false⟩
        (.bin .mul (some IntTy.u64) (.var 2) (.var 7))
        (.int IntTy.u64 (es * nc)) := by
      simpa [Nat.mod_eq_of_lt hnewlt] using hmul
    exact ExS.set hmul'
  have h7 : l7 9 = some (.int IntTy.u64 (es * nc)) := by simp [l7]
  have hparser : l7 0 = some .null := by simp [l7,l6,l4,Locals.upd,hp]
  have hskip : ExS Gen.prog ⟨l7,m,false⟩
      (.ite (.var 0) (.seq rpSetDelta (.seq rpMaxChk rpBudChk)) .skip)
      .normal ⟨l7,m,false⟩ := ExS.ite (bc := false) (evVarAt hparser) rfl ExS.skip
  obtain ⟨p, hal⟩ : ∃ p, allocStep m (es * nc) = .ok p := by
    unfold allocStep
    cases hm : readAllocMeta m with
    | none => exact ⟨(none, m), by simp⟩
    | some q =>
      simp only
      by_cases hcond : es * nc > q.2 ∨ 4294967296 ≤ q.1 ∨
          q.1 = allocMetaBlockId ∨ stackBlockBase ≤ q.1 ∨ (m q.1).isSome = true
      · exact ⟨(none, m), by rw [ite_eq_left hcond]⟩
      · exact ⟨_, by rw [ite_eq_right hcond]⟩
  obtain ⟨oid, m1⟩ := p
  cases oid with
    | none =>
      have hallocEx : ExS Gen.prog ⟨l7, m, false⟩ rpAlloc .normal
          ⟨l7.upd 6 .null, m1, false⟩ := by
        have h := exs_alloc_dst (lc := l7) (m := m) (d := 6) (sizeE := (.var 9))
          (t := IntTy.u64) (n := es * nc) (oid := none) (m1 := m1) (evVarAt h7) hal
        simpa [rpAlloc] using h
      have hm1 : m1 = m := GlTF.C.Alloc.allocStep_failure hal
      have h5 : (l7.upd 6 .null) 6 = some .null := by simp [Locals.upd]
      have hnot : EvE Gen.prog ⟨l7.upd 6 .null, m1, false⟩
          (.un .lnot IntTy.i32 (.var 6)) (boolVal true) :=
        evLnotNull (EvE.var h5)
      have hnull : ExS Gen.prog ⟨l7.upd 6 .null, m1, false⟩ rpNullChk
          (.ret (some (.int IntTy.i32 0))) ⟨l7.upd 6 .null, m1, false⟩ :=
        ExS.ite (bc := true) hnot (truthy_boolVal true) (ExS.ret (EvE.const _))
      have hlc8 : (l7.upd 6 .null) 7 = some (.int IntTy.u64 nc) := by
        simp [l7, l6, l4, Locals.upd, h8]
      refine ⟨l7.upd 6 .null, .int IntTy.i32 0, m1, ?_, hlc8,
        Or.inl ⟨rfl, by rw [hm1]⟩⟩
      exact ExS.seq hloadOld (ExS.seq hsetOld (ExS.seq hsetNew
        (ExS.seq hskip (ExS.seq hallocEx (ExS.seq_ret hnull)))))
    | some nb =>
      have hallocEx : ExS Gen.prog ⟨l7, m, false⟩ rpAlloc .normal
          ⟨l7.upd 6 (.ptr nb 0), m1, false⟩ := by
        have h := exs_alloc_dst (lc := l7) (m := m) (d := 6) (sizeE := (.var 9))
          (t := IntTy.u64) (n := es * nc) (oid := some nb) (m1 := m1) (evVarAt h7) hal
        simpa [rpAlloc] using h
      obtain ⟨hfresh, hnb_lt, hm1_nb_rep⟩ := allocStep_success_block hal
      have hm1_nb : m1 nb = some (List.replicate (es * nc) 0) := by
        simpa using hm1_nb_rep
      have hpp_ne_nb : pp ≠ nb := by
        intro heq
        rw [heq, hfresh] at hm
        simp at hm
      have hnb_ne_pp : nb ≠ pp := Ne.symm hpp_ne_nb
      have hm1_pp : m1 pp = some pblk := by
        rw [GlTF.C.Alloc.allocStep_success_other hal (b := pp) hppmeta hpp_ne_nb]
        exact hm
      let l5 := l7.upd 6 (.ptr nb 0)
      have h5 : l5 6 = some (.ptr nb 0) := by simp [l5]
      have h4' : l5 5 = some oldptr := by
        simp [l5, l7, l6, l4, Locals.upd]
      have h6' : l5 8 = some (.int IntTy.u64 (es * cap)) := by
        simp [l5, l7, l6, l4, Locals.upd]
      have h7' : l5 9 = some (.int IntTy.u64 (es * nc)) := by
        simp [l5, l7, l6, l4, Locals.upd]
      have h0' : l5 1 = some (.ptr pp po) := by
        simp [l5, l7, l6, l4, Locals.upd, h0]
      have hnot : EvE Gen.prog ⟨l5, m1, false⟩
          (.un .lnot IntTy.i32 (.var 6)) (boolVal false) :=
        evLnotPtr (evVarAt h5)
      have hnull : ExS Gen.prog ⟨l5, m1, false⟩ rpNullChk .normal ⟨l5, m1, false⟩ :=
        ExS.ite (bc := false) hnot (truthy_boolVal false) ExS.skip
      have hparser' : l5 0 = some .null := by simp [l5, hparser]
      have hc' : l5 4 = some (.ptr pp co) := by simp [l5,l7,l6,l4,Locals.upd,hc]
      have hupd (mx : Mem) : ExS Gen.prog ⟨l5,mx,false⟩ rpAllocUpd .normal ⟨l5,mx,false⟩ :=
        ExS.ite (bc := false) (EvE.land_false (evVarAt hparser') rfl)
          (truthy_boolVal false) ExS.skip
      let b := splice pblk po (encodeLE 8 (ptrPack (.ptr nb 0)))
      have hb : co + 8 ≤ b.length := by
        unfold b
        rw [splice_length _ _ _ (by rw [encodeLE_length]; exact hpo)]
        exact hco
      have hcapStore (mx : Mem) (h : l5 7 = some (.int IntTy.u64 nc)) :
          ExS Gen.prog ⟨l5,mx.upd pp b,false⟩ rpStoreCap .normal
            ⟨l5,(mx.upd pp b).upd pp (splice b co (encodeLE 8 nc)),false⟩ :=
        exsStoreU64At (evVarAt hc') (evVarAt h) rfl (by simp [Mem.upd]) hb
      rcases hold with hnullold | ⟨ob, oblk, hptrval, hob, hm_ob, hlen_ge, hpp_ne_ob, hob_meta⟩
      · -- old pointer is null: no copy, no free
        have hcopy : ExS Gen.prog ⟨l5, m1, false⟩ rpCopy .normal ⟨l5, m1, false⟩ := by
          have hv : EvE Gen.prog ⟨l5, m1, false⟩ (.var 5) .null := by
            rw [hnullold] at h4'; exact evVarAt h4'
          have hcond : EvE Gen.prog ⟨l5, m1, false⟩
              (.land (.var 5)
                (.bin .gt (some IntTy.u64) (.var 8)
                  (.cast IntTy.u64 (.const (.int IntTy.i32 0))))) (boolVal false) := by
            exact EvE.land_false hv (by simp [truthy])
          exact ExS.ite (bc := false) hcond (truthy_boolVal false) ExS.skip
        have hfree : ExS Gen.prog ⟨l5, m1, false⟩ rpFree .normal ⟨l5, m1, false⟩ := by
          have hv : EvE Gen.prog ⟨l5, m1, false⟩ (.var 5) .null := by
            rw [hnullold] at h4'; exact evVarAt h4'
          exact ExS.ite (bc := false) hv rfl ExS.skip
        have hstore := exsStorePtrAt (lc := l5) (m := m1) (ro := false)
          (addrE := (.var 1)) (valE := (.var 6))
          (evVarAt h0') (evVarAt h5) rfl hm1_pp hpo
        have hstore' : ExS Gen.prog ⟨l5, m1, false⟩ rpStorePtr .normal
            ⟨l5, m1.upd pp (splice pblk po (encodeLE 8 (ptrPack (.ptr nb 0)))), false⟩ := by
          simpa [rpStorePtr] using hstore
        have hlc8 : l5 7 = some (.int IntTy.u64 nc) := by
          simp [l5, l7, l6, l4, Locals.upd, h8]
        refine ⟨l5, .int IntTy.i32 1, (m1.upd pp b).upd pp (splice b co (encodeLE 8 nc)),
          ?_, hlc8, Or.inr ⟨m1.upd pp b, b, rfl, by simp [Mem.upd], rfl, Or.inr ⟨nb,
          List.replicate (es * nc) 0, rfl, hfresh, (GlTF.C.Alloc.allocStep_success hal).2.1,
          by simp [allocMetaBlockId]; omega,
          by simp [Mem.upd, hnb_ne_pp, hm1_nb],
          by simp,
          fun _ => rfl,
          fun ob' oblk' heq => by rw [hnullold] at heq; simp at heq,
          ⟨pblk, hm, hpo, by simp [Mem.upd,b]⟩, ?_⟩⟩⟩
        exact ExS.seq hloadOld (ExS.seq hsetOld (ExS.seq hsetNew
          (ExS.seq hskip (ExS.seq hallocEx (ExS.seq hnull (ExS.seq hcopy (ExS.seq hfree
            (ExS.seq (hupd _) (ExS.seq hstore' (ExS.seq (hcapStore _ hlc8)
              (ExS.ret (EvE.const _))))))))))))
        · intro x hxpp hxnb hxob hxm
          simp only [Mem.upd, ite_eq_right hxpp]
          have h1 := GlTF.C.Alloc.allocStep_success_other hal hxm hxnb
          simp [h1]
      · -- old pointer is a live block
        subst hptrval
        have hob_ne_nb : ob ≠ nb := by
          intro heq
          rw [heq, hfresh] at hm_ob
          simp at hm_ob
        have hnb_ne_ob : nb ≠ ob := Ne.symm hob_ne_nb
        have hm1_ob : m1 ob = some oblk := by
          rw [GlTF.C.Alloc.allocStep_success_other hal hob_meta hob_ne_nb]
          exact hm_ob
        have hbytes_len : (oblk.take (es * cap)).length = es * cap := by
          rw [List.length_take]; omega
        have holdb_le : es * cap ≤ es * nc := by
          by_cases he0 : es = 0
          · subst he0; simp
          · exact Nat.mul_le_mul_left es (Nat.le_trans hcaple hnc)
        have hcopy : ExS Gen.prog ⟨l5, m1, false⟩ rpCopy .normal
            ⟨l5, m1.upd nb (oblk.take (es * cap)
              ++ List.replicate (es * nc - es * cap) 0), false⟩ := by
          by_cases hold0 : es * cap = 0
          · have hz : es * cap = 0 := hold0
            rw [hz] at h6'
            have hv : EvE Gen.prog ⟨l5, m1, false⟩ (.var 5) (.ptr ob 0) :=
              evVarAt h4'
            have hgt := EvE.bin (evVarAt h6') (evConstCastU64Zero (s := ⟨l5, m1, false⟩))
              (evalBin_gt_u64 0 0 (by omega) (by decide))
            have hcond : EvE Gen.prog ⟨l5, m1, false⟩
                (.land (.var 5)
                  (.bin .gt (some IntTy.u64) (.var 8)
                    (.cast IntTy.u64 (.const (.int IntTy.i32 0))))) (boolVal false) :=
              EvE.land_true hv (by simp [truthy]) hgt (truthy_boolVal false)
            refine ExS.ite (bc := false) hcond (truthy_boolVal false) ?_
            rw [hz,
              show (oblk.take 0 ++ List.replicate (es * nc - 0) 0) =
                List.replicate (es * nc) 0 from by simp,
              Mem.upd_same_val m1 nb (List.replicate (es * nc) 0) hm1_nb]
            exact ExS.skip
          · have hmem : memcpyMem m1 (.ptr nb 0) (.ptr ob 0) (es * cap) =
                .ok (m1.upd nb (splice (List.replicate (es * nc) 0) 0
                  (oblk.take (es * cap)))) := by
              unfold memcpyMem
              have hnotov : ¬ (nb = ob ∧ 0 < 0 + es * cap ∧ 0 < 0 + es * cap) := by
                rintro ⟨heq, _⟩; exact hnb_ne_ob heq
              simp only [hnotov, ite_false]
              have hread : readBytes m1 ob 0 (es * cap) =
                  .ok (oblk.take (es * cap)) := by
                simp [readBytes, hm1_ob, hlen_ge]
              rw [hread]
              exact writeBytes_eq m1 nb 0 (List.replicate (es * nc) 0) hm1_nb
                (oblk.take (es * cap)) (by rw [List.length_replicate, hbytes_len]; omega)
            have hmc := ExS.memcpy (p := Gen.prog) (s := ⟨l5, m1, false⟩)
              (evVarAt h5) (evVarAt h4') (evVarAt h6') rfl hmem
            have hsp := splice_replicate_tail (oblk.take (es * cap)) (es * nc) (es * cap)
              hbytes_len (by omega)
            have hmc' : ExS Gen.prog ⟨l5, m1, false⟩
                (.memcpy (.var 6) (.var 5) (.var 8)) .normal
                ⟨l5, m1.upd nb (oblk.take (es * cap)
                  ++ List.replicate (es * nc - es * cap) 0), false⟩ := by
              simpa [hsp] using hmc
            have hv : EvE Gen.prog ⟨l5, m1, false⟩ (.var 5) (.ptr ob 0) :=
              evVarAt h4'
            have hgt : EvE Gen.prog ⟨l5, m1, false⟩
                (.bin .gt (some IntTy.u64) (.var 8)
                  (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
                (boolVal true) :=
              EvE.bin (evVarAt h6') (evConstCastU64Zero (s := ⟨l5, m1, false⟩))
                (by rw [evalBin_gt_u64 (es * cap) 0 (by omega) (by decide),
                  decide_eq_true (by omega : 0 < es * cap)])
            have hcond : EvE Gen.prog ⟨l5, m1, false⟩
                (.land (.var 5)
                  (.bin .gt (some IntTy.u64) (.var 8)
                    (.cast IntTy.u64 (.const (.int IntTy.i32 0))))) (boolVal true) :=
              EvE.land_true hv (by simp [truthy]) hgt (truthy_boolVal true)
            exact ExS.ite (bc := true) hcond (truthy_boolVal true) hmc'
        -- after the copy, free the old block and store the new pointer
        let m2 := m1.upd nb (oblk.take (es * cap)
          ++ List.replicate (es * nc - es * cap) 0)
        have hm2_nb : m2 nb = some (oblk.take (es * cap)
            ++ List.replicate (es * nc - es * cap) 0) := by
          simp [m2]
        have hm2_ob : m2 ob = some oblk := by
          simp [m2, hob_ne_nb, hm1_ob]
        have hfree : ExS Gen.prog ⟨l5, m2, false⟩ rpFree .normal
            ⟨l5, m2.erase ob, false⟩ := by
          have hv : EvE Gen.prog ⟨l5, m2, false⟩ (.var 5) (.ptr ob 0) :=
            evVarAt h4'
          exact ExS.ite (bc := true) hv rfl
            (ExS.freeAny (p := Gen.prog) (s := ⟨l5, m2, false⟩) hv rfl hob_meta hm2_ob)
        let m3 := m2.erase ob
        have hm3_pp : m3 pp = some pblk := by
          simp [m3, Mem.erase, hpp_ne_ob]
          have hpp_ne_nb : pp ≠ nb := by
            intro heq
            rw [heq, hfresh] at hm
            simp at hm
          simp [m2, hpp_ne_nb, hm1_pp]
        have hstore := exsStorePtrAt (lc := l5) (m := m3) (ro := false)
          (addrE := (.var 1)) (valE := (.var 6))
          (evVarAt h0') (evVarAt h5) rfl hm3_pp hpo
        have hstore' : ExS Gen.prog ⟨l5, m3, false⟩ rpStorePtr .normal
            ⟨l5, m3.upd pp (splice pblk po (encodeLE 8 (ptrPack (.ptr nb 0)))), false⟩ := by
          simpa [rpStorePtr] using hstore
        have holdb_le : es * cap ≤ es * nc := by
          by_cases he0 : es = 0
          · subst he0; simp
          · exact Nat.mul_le_mul_left es (Nat.le_trans hcaple hnc)
        have hlc8 : l5 7 = some (.int IntTy.u64 nc) := by
          simp [l5, l7, l6, l4, Locals.upd, h8]
        have hpost : ReservePost m (m3.upd pp (splice pblk po
              (encodeLE 8 (ptrPack (.ptr nb 0))))) pp po (.ptr ob 0) (es * cap)
            (es * nc) (.int IntTy.i32 1) := by
          refine Or.inr ⟨nb, oblk.take (es * cap) ++ List.replicate (es * nc - es * cap) 0,
            rfl, hfresh, (GlTF.C.Alloc.allocStep_success hal).2.1, ?_, ?_, ?_, ?_, ?_, ⟨pblk, hm, hpo, ?_⟩, ?_⟩
          · simp [allocMetaBlockId]; omega
          · simp [Mem.upd, hnb_ne_pp, m3, Mem.erase, Ne.symm hob_ne_nb, m2]
          · rw [List.length_append, hbytes_len, List.length_replicate]
            omega
          · intro h; exact absurd h (by simp)
          · intro ob' oblk' heq hmob hle
            injection heq with hb ho
            have hobe : ob' = ob := hb.symm
            subst hobe
            have hoblk : oblk' = oblk := by
              rw [hm_ob] at hmob
              exact Option.some.inj hmob.symm
            refine ⟨?_, ?_⟩
            · simp [Mem.upd, Ne.symm hpp_ne_ob, m3, Mem.erase]
            · rw [hoblk]
          · simp [Mem.upd]
          · intro x hxpp hxnb hxob hxm
            have hxneob := by
              simp [reserveOldIds] at hxob
              exact hxob
            simp only [Mem.upd, ite_eq_right hxpp]
            have h1 := GlTF.C.Alloc.allocStep_success_other hal hxm hxnb
            have h2 : m2 x = m1 x := by
              simp [m2, hxnb]
            have h3 : m3 x = m2 x := by
              simp [m3, Mem.erase, hxneob]
            simp [h1, h2, h3]
        refine ⟨l5, .int IntTy.i32 1, (m3.upd pp b).upd pp (splice b co (encodeLE 8 nc)),
          ?_, hlc8, Or.inr ⟨m3.upd pp b, b, rfl, by simp [Mem.upd], rfl, hpost⟩⟩
        exact ExS.seq hloadOld (ExS.seq hsetOld (ExS.seq hsetNew
          (ExS.seq hskip (ExS.seq hallocEx (ExS.seq hnull (ExS.seq hcopy (ExS.seq hfree
            (ExS.seq (hupd _) (ExS.seq hstore' (ExS.seq (hcapStore _ hlc8)
              (ExS.ret (EvE.const _))))))))))))

/-- Byte buffers use element size one, so capacity growth cannot overflow
    the multiplication guard. Both fields belong to the same struct. -/
theorem reserve_buffer_grow (lc : Locals) (m : Mem) (pp po co needed cap : Nat)
    (blk : Block) (oldptr : Val)
    (h0 : lc 0 = some .null) (h1 : lc 1 = some (.ptr pp po))
    (h2 : lc 2 = some (.int IntTy.u64 1))
    (h3 : lc 3 = some (.int IntTy.u64 needed))
    (h4 : lc 4 = some (.ptr pp co))
    (hm : m pp = some blk) (hp : po + 8 ≤ blk.length) (hc : co + 8 ≤ blk.length)
    (hptr : Fld blk po (ptrPack oldptr)) (hcapf : Fld blk co cap)
    (hneeded : needed < 18446744073709551616)
    (hold : oldptr = .null ∨ ∃ ob oblk, oldptr = .ptr ob 0 ∧ ob < 4294967295 ∧
      m ob = some oblk ∧ cap ≤ oblk.length ∧ pp ≠ ob ∧ ob ≠ allocMetaBlockId)
    (hmeta : pp ≠ allocMetaBlockId) (hlt : cap < needed) :
    ∃ lc' res nc out,
      ExS Gen.prog ⟨lc,m,false⟩ Gen.tg3json__reserve_bytes_parser.body
        (.ret (some res)) ⟨lc',out,false⟩ ∧
      needed ≤ nc ∧ nc < 18446744073709551616 ∧
      BufferGrowPost m out pp po co oldptr cap nc nc res := by
  have hcap64 := Nat.lt_trans hlt hneeded
  let es : Nat := 1
  have hes : es < 18446744073709551616 := by decide
  have hes0' : es ≠ 0 := by decide
  obtain ⟨nc, lg, hgx, -, hnc1, hnc2, hgt, -, -, -⟩ := grow_cap_correct
    (frameLocals [0, 1] [.int IntTy.u64 cap, .int IntTy.u64 needed]) m cap needed
    hcap64 hneeded rfl rfl
  have hncgt : cap < nc := hgt hlt
  have hcapld : EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.u64) (.var 4))
      (.int IntTy.u64 cap) := evLoadFld (evVarAt h4) hm hcapf
  have hleSkip : ExS Gen.prog ⟨lc, m, false⟩ (.ite rpLe rbRet1 .skip) .normal
      ⟨lc, m, false⟩ :=
    ExS.ite (bc := false)
      (EvE.bin (evVarAt h3) hcapld
        (by rw [evalBin_le_u64 needed cap hneeded hcap64,
          decide_eq_false (by omega)]))
      (truthy_boolVal false) ExS.skip
  have hcall : ExS Gen.prog ⟨lc, m, false⟩ rpCall .normal
      ⟨lc.upd 7 (.int IntTy.u64 nc), m, false⟩ := by
    have hargs := EvArgs.cons hcapld (EvArgs.cons (evVarAt h3) EvArgs.nil)
    exact ExS.call_dst (d := 7) (f := 104) (fn := Gen.tg3json__grow_cap)
      hargs rfl rfl hgx
  let l7 := lc.upd 7 (.int IntTy.u64 nc)
  have h7 : l7 7 = some (.int IntTy.u64 nc) := by simp [l7]
  have h2' : l7 2 = some (.int IntTy.u64 es) := by simp [l7, h2, es]
  have h4' : l7 4 = some (.ptr pp co) := by simp [l7, h4]
  have h1' : l7 1 = some (.ptr pp po) := by simp [l7, h1]
  have h0' : l7 0 = some .null := by simp [l7, h0]
  have hlim64 : 18446744073709551615 / es < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hdiv : EvE Gen.prog ⟨l7, m, false⟩
      (.bin .div (some IntTy.u64)
        (.cast IntTy.u64 (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
        (.var 2)) (.int IntTy.u64 (18446744073709551615 / es)) := by
    have hneg := evNegOneU64 (s := ⟨l7, m, false⟩)
    exact EvE.bin hneg (evVarAt h2')
      (evalBin_div_u64 18446744073709551615 es (by omega) hes hes0')
  have hbig : ¬ 18446744073709551615 / es < nc := by simp [es]; omega
  have hneT : EvE Gen.prog ⟨l7, m, false⟩
      (.bin .ne (some IntTy.u64) (.var 2)
        (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal true) :=
    EvE.bin (evVarAt h2') (evConstCastU64Zero (s := ⟨l7, m, false⟩))
      (by rw [evalBin_ne_u64 es 0 hes (by decide), decide_eq_true hes0'])
  have hgtF : EvE Gen.prog ⟨l7, m, false⟩
      (.bin .gt (some IntTy.u64) (.var 7)
        (.bin .div (some IntTy.u64)
          (.cast IntTy.u64 (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
          (.var 2))) (boolVal false) :=
    EvE.bin (evVarAt h7) hdiv
      (by rw [evalBin_gt_u64 nc (18446744073709551615 / es) hnc2 hlim64,
        decide_eq_false hbig])
  have hcheckSkip : ExS Gen.prog ⟨l7, m, false⟩ (.ite rpCheck rbRet0 .skip) .normal
      ⟨l7, m, false⟩ :=
    ExS.ite (bc := false)
      (EvE.land_true hneT (truthy_boolVal true) hgtF (truthy_boolVal false))
      (truthy_boolVal false) ExS.skip
  obtain ⟨lf,r,out,hbody,_,hpost⟩ := buffer_tail l7 m pp po co 1 needed cap nc blk oldptr
    h1' h2' h0' h4' hcapf hc h7 hm hp hptr hes hcap64 (by simpa using hcap64)
    (by simpa using hold) hmeta (Nat.le_of_lt hlt) hnc1 hnc2 (by simpa using hnc2)
  refine ⟨lf,r,nc,out,?_,hnc1,hnc2,by simpa using hpost⟩
  rw [reserve_parser_body_eq]
  exact ExS.seq hleSkip (ExS.seq hcall (ExS.seq hcheckSkip hbody))

/-- The byte buffer fields in tg3json__stringify[_pretty]. -/
structure WriterBuffer (m : Mem) (b o : Nat) (blk : Block) (ptr : Val)
    (len cap : Nat) : Prop where
  live : m b = some blk
  nonmeta : b ≠ allocMetaBlockId
  size : o + 32 ≤ blk.length
  parser : Fld blk (o + 0) (ptrPack .null)
  data : Fld blk (o + 8) (ptrPack ptr)
  length : Fld blk (o + 16) len
  capacity : Fld blk (o + 24) cap
  bound : cap < 18446744073709551616
  fits : len ≤ cap
  storage : (ptr = .null ∧ cap = 0) ∨ ∃ db bytes, ptr = .ptr db 0 ∧ db < stackBlockBase ∧
    m db = some bytes ∧ cap = bytes.length ∧ b ≠ db ∧ db ≠ allocMetaBlockId

/-- Grow success preserves the other fields and the payload prefix. -/
theorem WriterBuffer.grown {m out : Mem} {b o len cap nc : Nat} {blk : Block} {ptr : Val}
    (h : WriterBuffer m b o blk ptr len cap) (hlt : cap < nc)
    (hn : nc < 18446744073709551616)
    (post : BufferGrowPost m out b (o+8) (o+24) ptr cap nc nc (.int IntTy.i32 1)) :
    ∃ nb blk' bytes, WriterBuffer out b o blk' (.ptr nb 0) len nc ∧
      m nb = none ∧ out nb = some bytes ∧
      (∀ db old, ptr = .ptr db 0 → m db = some old →
        out db = none ∧ bytes = old ++ List.replicate (nc-cap) 0) ∧
      (∀ x, x ≠ b → x ≠ nb → x ∉ reserveOldIds ptr → x ≠ allocMetaBlockId →
        out x = m x) := by
  rcases post with ⟨he,_⟩ | ⟨mid,tmp,_,ht,rfl,hpost⟩
  · contradiction
  rcases hpost with ⟨he,_⟩ | ⟨nb,bytes,_,hfresh,low,hmeta,hbytes,hlen,_,hcopy,
    ⟨src,hs,_,hs'⟩,hframe⟩
  · contradiction
  have hnb : nb < 4294967295 := Nat.lt_trans low (by decide)
  have hb := h.live
  rw [hb] at hs
  cases hs
  rw [ht] at hs'
  cases hs'
  have hne : nb ≠ b := by intro e; subst nb; rw [hb] at hfresh; contradiction
  let t := splice blk (o+8) (encodeLE 8 (ptrPack (.ptr nb 0)))
  let u := splice t (o+24) (encodeLE 8 nc)
  have hs := h.size
  have htlen : t.length = blk.length := splice_length _ _ _ (by rw [encodeLE_length]; omega)
  have hu : u.length = blk.length := by
    unfold u
    rw [splice_length _ _ _ (by rw [encodeLE_length, htlen]; omega), htlen]
  have keep (i v : Nat) (hi : i = o+0 ∨ i = o+16) (hv : Fld blk i v) : Fld u i v := by
    apply Fld.splice_other (o := o+24) (bs := encodeLE 8 nc)
    · apply Fld.splice_other (o := o+8) (bs := encodeLE 8 (ptrPack (.ptr nb 0))) hv
      · rw [encodeLE_length]; omega
      · rw [encodeLE_length]; omega
    · rw [encodeLE_length, htlen]; omega
    · left; omega
  have hd : Fld u (o+8) (ptrPack (.ptr nb 0)) := by
    apply Fld.splice_other (o := o+24) (bs := encodeLE 8 nc)
    · exact Fld.splice_same (by omega) (ptrPack_lt2 hnb (by decide))
    · rw [encodeLE_length, htlen]; omega
    · left; omega
  have hc : Fld u (o+24) nc := Fld.splice_same (by rw [htlen]; omega) hn
  refine ⟨nb,u,bytes,⟨by simp [Mem.upd,u,t],h.nonmeta,by omega,
    keep _ _ (.inl rfl) h.parser,hd,keep _ _ (.inr rfl) h.length,hc,hn,
    Nat.le_trans h.fits (Nat.le_of_lt hlt),
    Or.inr ⟨nb,bytes,rfl,low,by simp [Mem.upd,hne,hbytes],hlen.symm,Ne.symm hne,hmeta⟩⟩,
    hfresh,by simp [Mem.upd,hne,hbytes],?_,?_⟩
  · intro db old he hm
    rcases h.storage with ⟨hp,_⟩ | ⟨d,data,hp,_,hd',hl,hbd,_⟩
    · rw [hp] at he; contradiction
    rw [he] at hp
    cases hp
    rw [hm] at hd'
    cases hd'
    obtain ⟨hf,hc'⟩ := hcopy db old he hm (Nat.le_of_eq hl)
    exact ⟨by simp [Mem.upd,Ne.symm hbd,hf],by simpa [hl] using hc'⟩
  · intro x hx hn' ho hx'
    simp [Mem.upd,hx,hframe x hx hn' ho hx']

theorem buf_append_empty (lc : Locals) (m : Mem) (hz : lc 2 = some (.int IntTy.u64 0)) :
    ExS Gen.prog ⟨lc,m,false⟩ Gen.tg3json__buf_append.body
      (.ret (some (.int IntTy.i32 1))) ⟨lc,m,false⟩ := by
  have he : EvE Gen.prog ⟨lc,m,false⟩
      (.bin .eq (some IntTy.u64) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
      (boolVal true) :=
    EvE.bin (evVarAt hz) (evConstCastU64Zero _) (evalBin_eq_u64_lit 0 0 (by decide) (by decide))
  exact ExS.seq_ret (ExS.ite (bc := true) he (truthy_boolVal true) (ExS.ret (EvE.const _)))

def bufferReserveCall (dst : Nat) (need : Expr) : Stmt :=
  .call (some dst) 255 [(.load .ptr (.field (.var 0) 0)), (.field (.var 0) 8),
    (.cast IntTy.u64 (.const (.int IntTy.i32 1))), need, (.field (.var 0) 24)]

/-- Compose the reserve proof with the actual argument expressions used by
    both append functions. On failure the entire input memory is unchanged. -/
theorem WriterBuffer.reserve {m : Mem} {b o len cap : Nat} {blk : Block} {ptr : Val}
    (h : WriterBuffer m b o blk ptr len cap) {lc : Locals} (dst : Nat)
    (h0 : lc 0 = some (.ptr b o)) {e : Expr} {n : Nat}
    (he : EvE Gen.prog ⟨lc,m,false⟩ e (.int IntTy.u64 n))
    (hn : n < 18446744073709551616) :
    ∃ res out, ExS Gen.prog ⟨lc,m,false⟩ (bufferReserveCall dst e) .normal
      ⟨lc.upd dst res,out,false⟩ ∧
      ((res = .int IntTy.i32 0 ∧ out = m ∧ cap < n) ∨
       (res = .int IntTy.i32 1 ∧
        ∃ ptr' blk' cap', WriterBuffer out b o blk' ptr' len cap' ∧ n ≤ cap' ∧
          ((n ≤ cap ∧ out = m ∧ ptr' = ptr ∧ cap' = cap) ∨
           (cap < n ∧ BufferGrowPost m out b (o+8) (o+24) ptr cap cap' cap' res)))) := by
  let args := [Val.null, .ptr b (o+8), .int IntTy.u64 1, .int IntTy.u64 n, .ptr b (o+24)]
  let l := frameLocals [0,1,2,3,4] args
  have hs := h.size
  have hv : EvE Gen.prog ⟨lc,m,false⟩ (.var 0) (.ptr b o) := evVarAt h0
  have hc : EvE Gen.prog ⟨lc,m,false⟩ (.cast IntTy.u64 (.const (.int IntTy.i32 1)))
      (.int IntTy.u64 1) := EvE.cast (EvE.const _) (evalCast_u64_u32_lt 1 (by decide))
  have ha : EvArgs Gen.prog ⟨lc,m,false⟩
      [(.load .ptr (.field (.var 0) 0)), (.field (.var 0) 8),
       (.cast IntTy.u64 (.const (.int IntTy.i32 1))), e, (.field (.var 0) 24)] args :=
    EvArgs.cons (evLoadNullAt (evFieldShift hv h.live (by omega)) h.live h.parser)
      (EvArgs.cons (evFieldShift hv h.live (by omega)) (EvArgs.cons hc
        (EvArgs.cons he (EvArgs.cons (evFieldShift hv h.live (by omega)) EvArgs.nil))))
  have call {lf : Locals} {r : Val} {out : Mem}
      (hx : ExS Gen.prog ⟨l,m,false⟩ Gen.tg3json__reserve_bytes_parser.body
        (.ret (some r)) ⟨lf,out,false⟩) :
      ExS Gen.prog ⟨lc,m,false⟩ (bufferReserveCall dst e) .normal ⟨lc.upd dst r,out,false⟩ :=
    ExS.call_dst (d := dst) (f := 255) (fn := Gen.tg3json__reserve_bytes_parser) ha rfl rfl hx
  by_cases hle : n ≤ cap
  · have hx := reserve_bytes_parser_no_grow l m b (o+24) n cap blk rfl rfl
      h.live h.capacity hn h.bound hle
    exact ⟨_,_,call hx,Or.inr ⟨rfl,ptr,blk,cap,h,hle,Or.inl ⟨hle,rfl,rfl,rfl⟩⟩⟩
  have hlt : cap < n := Nat.lt_of_not_ge hle
  obtain ⟨lf,r,nc,out,hx,hsize,hbound,hpost⟩ := reserve_buffer_grow l m b (o+8) (o+24)
    n cap blk ptr rfl rfl rfl rfl rfl h.live (by omega) (by omega) h.data h.capacity hn
    (by
      rcases h.storage with ⟨hp,_⟩ | ⟨d,bytes,hp,hd,hm,hl,hn',hm'⟩
      · exact Or.inl hp
      · exact Or.inr ⟨d,bytes,hp,Nat.lt_trans hd (by decide),hm,Nat.le_of_eq hl,hn',hm'⟩) h.nonmeta hlt
  refine ⟨_,_,call hx,?_⟩
  rcases hpost with hf | hg
  · exact Or.inl ⟨hf.1,hf.2,hlt⟩
  have hr := hg.choose_spec.choose_spec.1
  subst r
  obtain ⟨nb,blk',_,hb,_⟩ := h.grown (Nat.lt_of_lt_of_le hlt hsize) hbound (Or.inr hg)
  exact Or.inr ⟨rfl,_,blk',nc,hb,hsize,Or.inr ⟨hlt,Or.inr hg⟩⟩

end GlTF.C.Proofs
