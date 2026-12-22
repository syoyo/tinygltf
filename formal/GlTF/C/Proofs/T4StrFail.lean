import GlTF.C.Proofs.T4StrBase

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem sf_upd_self {m : Mem} {b : Nat} {blk : Block} (h : m b = some blk) : m.upd b blk = m := by
  funext x; simp only [Mem.upd]; split <;> simp_all

theorem set_error_call (lc : Locals) (m : Mem) (args : List Expr) (pp : Nat) (V : PV)
    (pb k : Nat) (hpp : m pp = some V.enc) (hW : V.WF) (hE : ErrOK pb V)
    (hpb : pb < 4294967295) (hk : k < 4294967296)
    (hargs : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr pp 0, .ptr pb k]) :
    ExS Gen.prog ⟨lc, m, false⟩ (.call none 74 args) .normal
      ⟨lc, m.upd pp { V with err := if V.err = 0 then ptrPack (.ptr pb k) else V.err }.enc,
        false⟩ := by
  have h0 : frameLocals [0, 1] [Val.ptr pp 0, .ptr pb k] 0 = some (.ptr pp 0) := rfl
  have h1 : frameLocals [0, 1] [Val.ptr pp 0, .ptr pb k] 1 = some (.ptr pb k) := rfl
  have hfe := evField0 (rr := false) h0 hpp (o := 16) (by simp)
  rcases hE with hz | ⟨o, he, hb, ho⟩
  · have hl := evLoadNullAt hfe hpp (by rw [← hz]; exact PV.fld_err hW)
    have body : ExS Gen.prog ⟨frameLocals [0, 1] [Val.ptr pp 0, .ptr pb k], m, false⟩
        Gen.tg3json__set_error.body .normal
        ⟨frameLocals [0, 1] [Val.ptr pp 0, .ptr pb k],
          m.upd pp (splice V.enc 16 (encodeLE 8 (ptrPack (.ptr pb k)))), false⟩ :=
      ExS.ite (bc := true) (evLnotNull hl) (by simp [truthy, boolVal])
        (exs_store_ptr (o := 16) h0 hpp (by simp)
          (EvE.var (s := ⟨_, m, false⟩) (i := 1) h1))
    have := ExS.call (f := 74) (fn := Gen.tg3json__set_error) hargs rfl rfl body (Or.inl rfl)
    simpa [hz, PV.splice_err] using this
  · have hl := evLoadPtrK hfe hpp (by rw [← he]; exact PV.fld_err hW) hb ho
    have body : ExS Gen.prog ⟨frameLocals [0, 1] [Val.ptr pp 0, .ptr pb k], m, false⟩
        Gen.tg3json__set_error.body .normal
        ⟨frameLocals [0, 1] [Val.ptr pp 0, .ptr pb k], m, false⟩ :=
      ExS.ite (bc := false) (evLnotPtr hl) (by simp [truthy, boolVal]) ExS.skip
    have := ExS.call (f := 74) (fn := Gen.tg3json__set_error) hargs rfl rfl body (Or.inl rfl)
    have hne : V.err ≠ 0 := by rw [he]; exact ptrPack_ne_zero pb o
    simp only [hne, if_false]
    rw [sf_upd_self hpp]
    exact this

theorem sf_post {m m' : Mem} {pp pb : Nat} {inp : Bytes} {V V' : PV} (S : List Nat)
    (hC : LexCtx m pp pb inp V) (hW' : V'.WF)
    (hpbS : pb ∉ S) (hppS : pp ∉ S) (hmS : allocMetaBlockId ∉ S)
    (hm' : ∀ x, m' x = if x = pp then some V'.enc else if x ∈ S then none else m x)
    (ha : V'.alloc = V.alloc := by rfl) (ht : V'.tot = V.tot := by rfl) :
    LexCtx m' pp pb inp V' ∧ Keep m m' (pp :: S) ∧ NoNew m m' [] ∧ (∀ x ∈ S, m' x = none) ∧
      readAllocMeta m' = readAllocMeta m := by
  obtain ⟨hpp, hW, hpb, hne, hppm, hpbm, hpbl, hinl, ⟨nx, rm, hra, hnx, hfree⟩, hAc⟩ := hC
  have hmeta : m' allocMetaBlockId = m allocMetaBlockId := by
    rw [hm']; simp [Ne.symm hppm, hmS]
  have hra' : readAllocMeta m' = readAllocMeta m := by
    unfold readAllocMeta; rw [hmeta]
  refine ⟨⟨by rw [hm']; simp, hW', by rw [hm']; simp [Ne.symm hne, hpbS, hpb], hne, hppm, hpbm,
      hpbl, hinl, ⟨nx, rm, by rw [hra']; exact hra, hnx, ?_⟩,
      fun a r h => by rw [ha, ht]; exact hAc a r (hra' ▸ h)⟩, ?_, ?_, ?_, hra'⟩
  · intro x hx hxm
    have := hfree x hx hxm
    rw [hm']
    have hxp : x ≠ pp := by intro h; subst h; simp [hpp] at this
    simp [hxp, this]
  · intro x hx _ _
    simp only [List.mem_cons, not_or] at hx
    rw [hm']; simp [hx.1, hx.2]
  · intro x hx _ _
    have hxp : x ≠ pp := by intro h; subst h; simp [hpp] at hx
    rw [hm']; simp [hxp, hx]
  · intro x hx
    have hxp : x ≠ pp := by intro h; subst h; exact hppS hx
    rw [hm']; simp [hxp, hx]

theorem sf_tail {l : Locals} {m2 : Mem} {pp : Nat} {W : PV} (h0 : l 0 = some (.ptr pp 0))
    (hm : m2 pp = some W.enc) :
    ExS Gen.prog ⟨l, m2, false⟩
      (.seq (.store .ptr (.field (.var 0) 72) (.const .null))
        (.seq (.store (.int ⟨64, false⟩) (.field (.var 0) 80)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
          (.store (.int ⟨64, false⟩) (.field (.var 0) 88)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))))
      .normal ⟨l, m2.upd pp { W with sbuf := 0, slen := 0, scap := 0 }.enc, false⟩ := by
  have hz : ∀ mm : Mem, EvE Gen.prog ⟨l, mm, false⟩
      (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int IntTy.u64 0) :=
    fun mm => EvE.cast (EvE.const _) rfl
  have s1 := exs_store_ptr (o := 72) h0 hm (by simp) (EvE.const (s := ⟨l, m2, false⟩) .null)
  rw [show ptrPack .null = 0 from rfl, PV.splice_sbuf] at s1
  have hm1 : (m2.upd pp { W with sbuf := 0 }.enc) pp = some { W with sbuf := 0 }.enc := by
    simp [Mem.upd]
  have s2 := exs_store_u64 (o := 80) h0 hm1 (by simp) (hz _)
  rw [PV.splice_slen, Mem.upd_upd_same] at s2
  have hm2 : (m2.upd pp { W with sbuf := 0, slen := 0 }.enc) pp =
      some { W with sbuf := 0, slen := 0 }.enc := by simp [Mem.upd]
  have s3 := exs_store_u64 (o := 88) h0 hm2 (by simp) (hz _)
  rw [PV.splice_scap, Mem.upd_upd_same] at s3
  exact ExS.seq s1 (ExS.seq s2 s3)

theorem str_fail_call (lc : Locals) (m : Mem) (args : List Expr) (pp pb : Nat) (inp : Bytes)
    (V : PV) (acc : Bytes) (k : Nat)
    (hC : LexCtx m pp pb inp V) (hB : BufAt m pp pb V acc) (hE : ErrOK pb V)
    (hcur : CurAt V pb k) (hk : k ≤ inp.length)
    (hargs : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr pp 0]) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none 80 args) .normal ⟨lc, m', false⟩ ∧
      LexCtx m' pp pb inp
        { V with err := (if V.err = 0 then V.cur else V.err), sbuf := 0, slen := 0, scap := 0 } ∧
      Keep m m' (pp :: sbId V) ∧ NoNew m m' [] ∧ (∀ x ∈ sbId V, m' x = none) ∧
      readAllocMeta m' = readAllocMeta m := by
  have hC0 := hC
  obtain ⟨hpp, hW, hpb, hne, hppm, hpbm, hpbl, hinl, _⟩ := hC0
  let l := frameLocals [0] [Val.ptr pp 0]
  have h0 : l 0 = some (.ptr pp 0) := rfl
  let V1 : PV := { V with err := if V.err = 0 then V.cur else V.err }
  have hW1 : V1.WF := ⟨hW.1, hW.2.1, by
    show W64 (if V.err = 0 then V.cur else V.err); split
    · exact hW.1
    · exact hW.2.2.1, hW.2.2.2⟩
  have hWf : ({ V1 with sbuf := 0, slen := 0, scap := 0 } : PV).WF := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := hW1
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, by show (0:Nat) < _; decide,
      by show (0:Nat) < _; decide, by show (0:Nat) < _; decide, a13, a14⟩
  -- the set_error call
  have hargs1 : EvArgs Gen.prog ⟨l, m, false⟩
      [.var 0, .load .ptr (.field (.var 0) 0)] [.ptr pp 0, .ptr pb k] :=
    EvArgs.cons (EvE.var (s := ⟨l, m, false⟩) (i := 0) h0)
      (EvArgs.cons (evLoadPtrK (evField0 h0 hpp (by simp)) hpp
        (by rw [← hcur]; exact PV.fld_cur hW) hpbl (by omega)) EvArgs.nil)
  have sc := set_error_call l m _ pp V pb k hpp hW hE hpbl (by omega) hargs1
  rw [← hcur] at sc
  have hm1 : (m.upd pp V1.enc) pp = some V1.enc := by simp [Mem.upd]
  rcases hB with ⟨hs0, _, _, _⟩ | ⟨sb, sblk, hs, hsb, hsm, hsp, hspb, hsmeta, hlen, _, _⟩
  · -- no scratch buffer
    have hsid : sbId V = [] := by simp [sbId, hs0]
    have hl := evLoadNullAt (evField0 (rr := false) h0 hm1 (o := 72) (by simp)) hm1
      (by have := PV.fld_sbuf hW1; rwa [show V1.sbuf = 0 from hs0] at this)
    have hite : ExS Gen.prog ⟨l, m.upd pp V1.enc, false⟩
        (.ite (.load .ptr (.field (.var 0) 72))
          (.free (.load .ptr (.field (.var 0) 72)) (.load (.int ⟨64, false⟩) (.field (.var 0) 88)))
          .skip) .normal ⟨l, m.upd pp V1.enc, false⟩ :=
      ExS.ite (bc := false) hl (by simp [truthy]) ExS.skip
    have body := ExS.seq sc (ExS.seq hite (sf_tail h0 hm1))
    have hcall := ExS.call (f := 80) (fn := Gen.tg3json__str_fail) hargs rfl rfl body (Or.inl rfl)
    refine ⟨_, hcall, ?_⟩
    rw [Mem.upd_upd_same, hsid]
    exact sf_post [] hC hWf (by simp) (by simp) (by simp) (fun x => by simp [Mem.upd] <;> rfl)
  · -- free the scratch buffer
    have hsid : sbId V = [sb] := by
      have : V.sbuf ≠ 0 := by rw [hs]; exact ptrPack_ne_zero sb 0
      simp only [sbId, this, if_false, pkBlock]
      rw [hs]
      show [(1 + sb * 4294967296 + 0 - 1) / 4294967296] = [sb]
      congr 1; omega
    have hsm1 : (m.upd pp V1.enc) sb = some sblk := by simp [Mem.upd, hsp, hsm]
    have hl := evLoadPtrK (pb := sb) (k := 0)
      (evField0 (rr := false) h0 hm1 (o := 72) (by simp)) hm1
      (by have := PV.fld_sbuf hW1; rwa [show V1.sbuf = _ from hs] at this) hsb (by decide)
    have hsz := evLoadFld (evField0 (rr := false) h0 hm1 (o := 88) (by simp)) hm1
      (PV.fld_scap hW1)
    have hfree := ExS.free (s := ⟨l, m.upd pp V1.enc, false⟩) hl hsz rfl hsmeta hsm1 hlen
    have hite : ExS Gen.prog ⟨l, m.upd pp V1.enc, false⟩
        (.ite (.load .ptr (.field (.var 0) 72))
          (.free (.load .ptr (.field (.var 0) 72)) (.load (.int ⟨64, false⟩) (.field (.var 0) 88)))
          .skip) .normal ⟨l, (m.upd pp V1.enc).erase sb, false⟩ :=
      ExS.ite (bc := true) hl (by simp [truthy]) hfree
    have hm2 : ((m.upd pp V1.enc).erase sb) pp = some V1.enc := by
      simp [Mem.erase, Mem.upd, Ne.symm hsp]
    have body := ExS.seq sc (ExS.seq hite (sf_tail h0 hm2))
    have hcall := ExS.call (f := 80) (fn := Gen.tg3json__str_fail) hargs rfl rfl body (Or.inl rfl)
    refine ⟨_, hcall, ?_⟩
    rw [hsid]
    exact sf_post [sb] hC hWf (by simp [Ne.symm hspb]) (by simp [Ne.symm hsp])
      (by simp [Ne.symm hsmeta]) (fun x => by
        by_cases hx : x = pp
        · subst hx; simp [Mem.upd] <;> rfl
        · by_cases hx2 : x = sb
          · subst hx2; simp [Mem.upd, Mem.erase, hsp]
          · simp [Mem.upd, Mem.erase, hx, hx2])

end GlTF.C.Proofs
