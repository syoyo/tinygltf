/-
  T4: `tg3json__parse_number` (fid 106) refines `Json.parseNumber` +
  `JsonTree.numberValue`.
-/
import GlTF.C.Proofs.T4TreeCtx
import GlTF.C.Proofs.T4TreeAux
import GlTF.C.Proofs.T4NumberSpan
import GlTF.C.Proofs.T4F32

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-! ## Generated-code shapes -/

private def npCurLoad : Expr := .load .ptr (.field (.var 0) 0)
private def npEndLoad : Expr := .load .ptr (.field (.var 0) 8)
private def npPfLoad : Expr := .load (.int ⟨32, true⟩) (.field (.var 0) 64)
private def npByte4 : Expr :=
  .cast ⟨32, true⟩ (.load (.int ⟨8, true⟩) (.var 4))
private def npC32 (k : Nat) : Expr := .const (.int IntTy.i32 k)
private def npSetP : Stmt := .set 4 (.field (.var 4) 1)
private def npSetReal : Stmt := .set 5 (npC32 1)
private def npRet (k : Nat) : Stmt := .ret (some (npC32 k))
private def npErrStmt : Stmt := .seq (.call none 74 [(.var 0), npCurLoad]) (npRet 0)
private def npOutField : Expr := .field (.field (.var 1) 8) 0
private def npStoreCur : Stmt := .store .ptr (.field (.var 0) 0) (.var 4)
private def npStoreType (k : Nat) : Stmt :=
  .store (.int ⟨32, false⟩) (.field (.var 1) 0) (.cast ⟨32, false⟩ (npC32 k))

private def npLtEnd : Expr := .bin .lt none (.var 4) npEndLoad
private def npGeEnd : Expr := .bin .ge none (.var 4) npEndLoad
private def npByteCmp (op : BinOp) (k : Nat) : Expr :=
  .bin op (some IntTy.i32) npByte4 (npC32 k)
private def npMinusCond : Expr := .land npLtEnd (npByteCmp .eq 45)
private def npDotCond : Expr := .land npLtEnd (npByteCmp .eq 46)
private def npExpCond : Expr :=
  .land npLtEnd (.lor (npByteCmp .eq 101) (npByteCmp .eq 69))
private def npExpSignCond : Expr :=
  .land npLtEnd (.lor (npByteCmp .eq 43) (npByteCmp .eq 45))
private def npZeroCond : Expr := npByteCmp .eq 48
private def npFirstDigitCond : Expr :=
  .land (npByteCmp .ge 49) (npByteCmp .le 57)
private def npBadDigitCond : Expr :=
  .lor (.lor npGeEnd (npByteCmp .lt 48)) (npByteCmp .gt 57)

private def npLoopCond : Expr :=
  .land (.land npLtEnd (npByteCmp .ge 48)) (npByteCmp .le 57)
private def npLoopBody : Stmt := .ite npLoopCond npSetP .brk

private theorem np_loop0_eq : Gen.tg3json__parse_number_loop0 = .loop npLoopBody .skip := rfl
private theorem np_loop1_eq : Gen.tg3json__parse_number_loop1 = .loop npLoopBody .skip := rfl
private theorem np_loop2_eq : Gen.tg3json__parse_number_loop2 = .loop npLoopBody .skip := rfl

private def npIntIte : Stmt :=
  .ite npZeroCond npSetP
    (.ite npFirstDigitCond
      (.seq npSetP Gen.tg3json__parse_number_loop0)
      npErrStmt)

private def npFracIte : Stmt :=
  .ite npDotCond
    (.seq npSetReal (.seq npSetP
      (.seq (.ite npBadDigitCond npErrStmt .skip)
        Gen.tg3json__parse_number_loop1)))
    .skip

private def npExpIte : Stmt :=
  .ite npExpCond
    (.seq npSetReal (.seq npSetP
      (.seq (.ite npExpSignCond npSetP .skip)
        (.seq (.ite npBadDigitCond npErrStmt .skip)
          Gen.tg3json__parse_number_loop2))))
    .skip

private def npCall73 : Stmt :=
  .call (some 6) 73 [(.var 3), (.var 4), npOutField]
private def npIntBranch : Stmt :=
  .ite (.un .lnot ⟨32, true⟩ (.var 5))
    (.seq npCall73
      (.ite (.var 6)
        (.seq (npStoreType 2) (.seq npStoreCur (npRet 1)))
        .skip))
    .skip

private def npCall100 : Stmt :=
  .call (some 6) 100 [(.var 3), (.var 4), npOutField, (.var 2)]
private def npF32Ite : Stmt :=
  .ite npPfLoad
    (.store .f64 npOutField
      (.f64FromBits (.call 101 [(.f64ToBits (.load .f64 npOutField))])))
    .skip
private def npRealBranch : Stmt :=
  .seq npCall100
    (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 6)) npErrStmt .skip)
      (.seq npF32Ite
        (.seq (npStoreType 3) (.seq npStoreCur (npRet 1)))))

private theorem np_body_eq :
    Gen.tg3json__parse_number.body =
      .seq (.set 3 npCurLoad)
        (.seq (.set 4 npCurLoad)
          (.seq (.set 5 (npC32 0))
            (.seq (.ite npMinusCond npSetP .skip)
              (.seq (.ite npGeEnd npErrStmt .skip)
                (.seq npIntIte
                  (.seq npFracIte
                    (.seq npExpIte
                      (.seq npIntBranch npRealBranch)))))))) := rfl

/-! ## Basic expression evaluation -/

private theorem np_evField4 {lc : Locals} {m : Mem} {pb : Nat} {pblk : Block} {off k : Nat}
    (h4 : lc 4 = some (.ptr pb off)) (hm : m pb = some pblk)
    (hk : off + k ≤ pblk.length) :
    EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 4) k) (.ptr pb (off + k)) := by
  exact EvE.field (EvE.var h4) (by simp [ptrAddN, hm, hk])

private theorem np_exsSetP {lc : Locals} {m : Mem} {pb : Nat} {pblk : Block} {off : Nat}
    (h4 : lc 4 = some (.ptr pb off)) (hm : m pb = some pblk)
    (hk : off + 1 ≤ pblk.length) :
    ExS Gen.prog ⟨lc, m, false⟩ npSetP .normal
      ⟨lc.upd 4 (.ptr pb (off + 1)), m, false⟩ := by
  have h := ExS.set (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := 4)
    (np_evField4 (lc := lc) (m := m) (pb := pb) (pblk := pblk) (off := off) (k := 1) h4 hm hk)
  simpa [npSetP] using h

private theorem np_evParserEnd {lc : Locals} {m : Mem} {pp pb e : Nat} {V : PV}
    (h0 : lc 0 = some (.ptr pp 0)) (hmP : m pp = some V.enc) (hW : V.WF)
    (hEnd : EndAt V pb e) (hpb : pb < 4294967295) (he : e < 4294967296) :
    EvE Gen.prog ⟨lc, m, false⟩ npEndLoad (.ptr pb e) := by
  have hfld : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 0) 8) (.ptr pp 8) :=
    evField0 (lc := lc) (m := m) (rr := false) (j := 0) (b := pp) (blk := V.enc)
      h0 hmP (o := 8) (by simp [PV.enc_length])
  have hf : Fld V.enc 8 (ptrPack (.ptr pb e)) := by
    have := PV.fld_endp hW
    unfold EndAt at hEnd
    simpa [hEnd] using this
  exact evLoadPtrK (lc := lc) (m := m) (rr := false) (e := .field (.var 0) 8)
    (b := pp) (o := 8) (blk := V.enc) (pb := pb) (k := e) hfld hmP hf hpb he

private theorem np_evParserCur {lc : Locals} {m : Mem} {pp pb k0 : Nat} {V : PV}
    (h0 : lc 0 = some (.ptr pp 0)) (hmP : m pp = some V.enc) (hW : V.WF)
    (hCur : CurAt V pb k0) (hpb : pb < 4294967295) (hk : k0 < 4294967296) :
    EvE Gen.prog ⟨lc, m, false⟩ npCurLoad (.ptr pb k0) := by
  have hfld : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 0) 0) (.ptr pp 0) :=
    evField0 (lc := lc) (m := m) (rr := false) (j := 0) (b := pp) (blk := V.enc)
      h0 hmP (o := 0) (by simp [PV.enc_length])
  have hf : Fld V.enc 0 (ptrPack (.ptr pb k0)) := by
    have := PV.fld_cur hW
    unfold CurAt at hCur
    simpa [hCur] using this
  exact evLoadPtrK (lc := lc) (m := m) (rr := false) (e := .field (.var 0) 0)
    (b := pp) (o := 0) (blk := V.enc) (pb := pb) (k := k0) hfld hmP hf hpb hk

private theorem np_PV_take_pf32 {V : PV} (hpf : V.pf < 4294967296) :
    List.take 4 (List.drop 64 V.enc) = encodeLE 4 V.pf := by
  have hslot : (V.enc.drop 64).take 8 = encodeLE 8 V.pf := by
    have := (PV.slot V).2.2.2.2.2.2.2.2.1
    exact this
  have htake : List.take 4 (List.drop 64 V.enc) =
      List.take 4 (List.take 8 (List.drop 64 V.enc)) := by
    rw [List.take_take]
    simp
  rw [htake, hslot, encodeLE8_eq]
  rw [Nat.mod_eq_of_lt hpf, Nat.div_eq_of_lt hpf]
  simp [encodeLE]

private theorem np_evParserPf {lc : Locals} {m : Mem} {pp : Nat} {V : PV}
    (h0 : lc 0 = some (.ptr pp 0)) (hmP : m pp = some V.enc) (hW : V.WF)
    (hpf : V.pf < 4294967296) :
    EvE Gen.prog ⟨lc, m, false⟩ npPfLoad (.int IntTy.i32 V.pf) := by
  have hfld : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 0) 64) (.ptr pp 64) :=
    evField0 (lc := lc) (m := m) (rr := false) (j := 0) (b := pp) (blk := V.enc)
      h0 hmP (o := 64) (by simp [PV.enc_length])
  have hq : 64 + 4 ≤ V.enc.length := by simp [PV.enc_length]
  have hv : V.pf < 256 ^ 4 := by simpa using hpf
  have hload : C.load m (.int ⟨32, true⟩) (.ptr pp 64) =
      .ok (.int ⟨32, true⟩ V.pf) :=
    loadIntAt m pp 64 V.enc ⟨32, true⟩ 4 V.pf rfl hmP hq hv (np_PV_take_pf32 hpf)
  exact EvE.load hfld (by simpa [IntTy.i32] using hload)

private theorem np_evPtrLt4 {lc : Locals} {m : Mem} {pp pb e : Nat} {V : PV}
    (h0 : lc 0 = some (.ptr pp 0)) (hmP : m pp = some V.enc) (hW : V.WF)
    (hEnd : EndAt V pb e) (hpb : pb < 4294967295) (he : e < 4294967296)
    {off : Nat} (h4 : lc 4 = some (.ptr pb off))
    (h4le : off < 4294967296) :
    EvE Gen.prog ⟨lc, m, false⟩ npLtEnd (boolVal (decide (off < e))) := by
  have h := evPtrLt (s := ⟨lc, m, false⟩) (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := 4) h4)
    (np_evParserEnd (lc := lc) (m := m) (pp := pp) (pb := pb) (e := e) (V := V)
      h0 hmP hW hEnd hpb he)
  simpa [npLtEnd] using h

private theorem np_evPtrGe4 {lc : Locals} {m : Mem} {pp pb e : Nat} {V : PV}
    (h0 : lc 0 = some (.ptr pp 0)) (hmP : m pp = some V.enc) (hW : V.WF)
    (hEnd : EndAt V pb e) (hpb : pb < 4294967295) (he : e < 4294967296)
    {off : Nat} (h4 : lc 4 = some (.ptr pb off)) :
    EvE Gen.prog ⟨lc, m, false⟩ npGeEnd (boolVal (decide (off ≥ e))) := by
  have h := evPtrGe (s := ⟨lc, m, false⟩) (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := 4) h4)
    (np_evParserEnd (lc := lc) (m := m) (pp := pp) (pb := pb) (e := e) (V := V)
      h0 hmP hW hEnd hpb he)
  simpa [npGeEnd] using h

private theorem np_evByte4 {lc : Locals} {m : Mem} {pb off : Nat} {pblk : Block} {c : UInt8}
    (h4 : lc 4 = some (.ptr pb off)) (hm : m pb = some pblk)
    (ho : off < pblk.length) (hc : pblk[off]? = some c) :
    EvE Gen.prog ⟨lc, m, false⟩ npByte4 (.int IntTy.i32 (byteI32 c)) := by
  have hcl := UInt8.toNat_lt c
  have hl : EvE Gen.prog ⟨lc, m, false⟩
      (.load (.int ⟨8, true⟩) (.var 4)) (.int IntTy.i8 c.toNat) :=
    EvE.load (EvE.var h4) (load_i8_byte m pb pblk off c hm ho hc)
  exact EvE.cast hl (evalCast_i32_i8 c.toNat hcl)

private theorem np_evByteEq4 {lc : Locals} {m : Mem} {pb off k : Nat} {pblk : Block}
    {c : UInt8} (h4 : lc 4 = some (.ptr pb off)) (hm : m pb = some pblk)
    (ho : off < pblk.length) (hc : pblk[off]? = some c) (hk : k < 128) :
    EvE Gen.prog ⟨lc, m, false⟩ (npByteCmp .eq k) (boolVal (decide (c.toNat = k))) := by
  have h := EvE.bin (np_evByte4 h4 hm ho hc)
    (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int IntTy.i32 k))
    (evalBin_eq_i32_gen (byteI32 c) k (byteI32_lt c) (by omega))
  have hkto : IntTy.i32.toInt k = (k : Int) := toInt_i32_lit k (by omega)
  by_cases hck : c.toNat = k
  · have ht : IntTy.i32.toInt (byteI32 c) = (k : Int) :=
      (byteI32_eq_iff c k hk).mpr hck
    have hres : boolVal (IntTy.i32.toInt (byteI32 c) = IntTy.i32.toInt k) =
        boolVal (decide (c.toNat = k)) := by
      rw [hkto]; simp [ht, hck]
    simpa [npByteCmp, npC32, hres] using h
  · have ht : IntTy.i32.toInt (byteI32 c) ≠ (k : Int) :=
      fun h0 => hck ((byteI32_eq_iff c k hk).mp h0)
    have hres : boolVal (IntTy.i32.toInt (byteI32 c) = IntTy.i32.toInt k) =
        boolVal (decide (c.toNat = k)) := by
      rw [hkto]; simp [ht, hck]
    simpa [npByteCmp, npC32, hres] using h

private theorem np_evByteGe4 {lc : Locals} {m : Mem} {pb off k : Nat} {pblk : Block}
    {c : UInt8} (h4 : lc 4 = some (.ptr pb off)) (hm : m pb = some pblk)
    (ho : off < pblk.length) (hc : pblk[off]? = some c) (hk : k < 2147483648) :
    EvE Gen.prog ⟨lc, m, false⟩ (npByteCmp .ge k)
      (boolVal (decide (IntTy.i32.toInt (byteI32 c) ≥ (k : Int)))) := by
  have h := EvE.bin (np_evByte4 h4 hm ho hc)
    (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int IntTy.i32 k))
    (evalBin_ge_i32_toInt (byteI32 c) k (byteI32_lt c) (by omega))
  have hkto : IntTy.i32.toInt k = (k : Int) := toInt_i32_lit k hk
  simpa [npByteCmp, npC32, hkto] using h

private theorem np_evByteLe4 {lc : Locals} {m : Mem} {pb off k : Nat} {pblk : Block}
    {c : UInt8} (h4 : lc 4 = some (.ptr pb off)) (hm : m pb = some pblk)
    (ho : off < pblk.length) (hc : pblk[off]? = some c) (hk : k < 2147483648) :
    EvE Gen.prog ⟨lc, m, false⟩ (npByteCmp .le k)
      (boolVal (decide (IntTy.i32.toInt (byteI32 c) ≤ (k : Int)))) := by
  have h := EvE.bin (np_evByte4 h4 hm ho hc)
    (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int IntTy.i32 k))
    (evalBin_le_i32_toInt (byteI32 c) k (byteI32_lt c) (by omega))
  have hkto : IntTy.i32.toInt k = (k : Int) := toInt_i32_lit k hk
  simpa [npByteCmp, npC32, hkto] using h

private theorem np_evByteLt4 {lc : Locals} {m : Mem} {pb off k : Nat} {pblk : Block}
    {c : UInt8} (h4 : lc 4 = some (.ptr pb off)) (hm : m pb = some pblk)
    (ho : off < pblk.length) (hc : pblk[off]? = some c) (hk : k < 2147483648) :
    EvE Gen.prog ⟨lc, m, false⟩ (npByteCmp .lt k)
      (boolVal (decide (IntTy.i32.toInt (byteI32 c) < (k : Int)))) := by
  have h := EvE.bin (np_evByte4 h4 hm ho hc)
    (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int IntTy.i32 k))
    (evalBin_lt_i32_toInt (byteI32 c) k (byteI32_lt c) (by omega))
  have hkto : IntTy.i32.toInt k = (k : Int) := toInt_i32_lit k hk
  simpa [npByteCmp, npC32, hkto] using h

private theorem np_evByteGt4 {lc : Locals} {m : Mem} {pb off k : Nat} {pblk : Block}
    {c : UInt8} (h4 : lc 4 = some (.ptr pb off)) (hm : m pb = some pblk)
    (ho : off < pblk.length) (hc : pblk[off]? = some c) (hk : k < 2147483648) :
    EvE Gen.prog ⟨lc, m, false⟩ (npByteCmp .gt k)
      (boolVal (decide (IntTy.i32.toInt (byteI32 c) > (k : Int)))) := by
  have h := EvE.bin (np_evByte4 h4 hm ho hc)
    (EvE.const (p := Gen.prog) (s := ⟨lc, m, false⟩) (.int IntTy.i32 k))
    (evalBin_gt_i32_toInt (byteI32 c) k (byteI32_lt c) (by omega))
  have hkto : IntTy.i32.toInt k = (k : Int) := toInt_i32_lit k hk
  simpa [npByteCmp, npC32, hkto] using h

/-! ## Condition evaluation -/

private theorem np_evMinusT {lc : Locals} {m : Mem} {pp pb e off : Nat} {V : PV}
    {pblk : Block} {c : UInt8}
    (h0 : lc 0 = some (.ptr pp 0)) (hmP : m pp = some V.enc) (hW : V.WF)
    (hEnd : EndAt V pb e) (hpb : pb < 4294967295) (he32 : e < 4294967296)
    (h4 : lc 4 = some (.ptr pb off)) (h4lt : off < 4294967296)
    (he : e ≤ pblk.length) (hmI : m pb = some pblk) (hlt : off < e) (hbyte : pblk[off]? = some c) :
    EvE Gen.prog ⟨lc, m, false⟩ npMinusCond (boolVal (decide (c.toNat = 45))) := by
  have hltEv := np_evPtrLt4 (lc := lc) (m := m) (pp := pp) (pb := pb) (e := e) (V := V)
    (off := off) h0 hmP hW hEnd hpb he32 h4 h4lt
  have hltT : EvE Gen.prog ⟨lc, m, false⟩ npLtEnd (boolVal true) := by
    have hb : decide (off < e) = true := decide_eq_true hlt
    simpa [hb] using hltEv
  have hEq := np_evByteEq4 (lc := lc) (m := m) (pb := pb) (off := off) (k := 45)
    (pblk := pblk) (c := c) h4 hmI (by omega) hbyte (by decide)
  have hand := evLandBool (loc := lc) (m := m) (ro := false)
    (aE := npLtEnd) (bE := npByteCmp .eq 45) (a := true) (b := decide (c.toNat = 45))
    hltT hEq
  simpa [npMinusCond] using hand

private theorem np_evMinusF {lc : Locals} {m : Mem} {pp pb e off : Nat} {V : PV}
    (h0 : lc 0 = some (.ptr pp 0)) (hmP : m pp = some V.enc) (hW : V.WF)
    (hEnd : EndAt V pb e) (hpb : pb < 4294967295) (he32 : e < 4294967296)
    (h4 : lc 4 = some (.ptr pb off)) (h4lt : off < 4294967296)
    (hge : e ≤ off) :
    EvE Gen.prog ⟨lc, m, false⟩ npMinusCond (boolVal false) := by
  have hltEv := np_evPtrLt4 (lc := lc) (m := m) (pp := pp) (pb := pb) (e := e) (V := V)
    (off := off) h0 hmP hW hEnd hpb he32 h4 h4lt
  have hnot : ¬ (off < e) := by omega
  have hltF : EvE Gen.prog ⟨lc, m, false⟩ npLtEnd (boolVal false) := by
    simpa [hnot] using hltEv
  have hand := EvE.land_false (p := Gen.prog) (s := ⟨lc, m, false⟩)
    (b := npByteCmp .eq 45) hltF (truthy_boolVal false)
  simpa [npMinusCond] using hand

private theorem np_evDotT {lc : Locals} {m : Mem} {pp pb e off : Nat} {V : PV}
    {pblk : Block} {c : UInt8}
    (h0 : lc 0 = some (.ptr pp 0)) (hmP : m pp = some V.enc) (hW : V.WF)
    (hEnd : EndAt V pb e) (hpb : pb < 4294967295) (he32 : e < 4294967296)
    (h4 : lc 4 = some (.ptr pb off)) (h4lt : off < 4294967296)
    (he : e ≤ pblk.length) (hmI : m pb = some pblk) (hlt : off < e) (hbyte : pblk[off]? = some c) :
    EvE Gen.prog ⟨lc, m, false⟩ npDotCond (boolVal (decide (c.toNat = 46))) := by
  have hltEv := np_evPtrLt4 (lc := lc) (m := m) (pp := pp) (pb := pb) (e := e) (V := V)
    (off := off) h0 hmP hW hEnd hpb he32 h4 h4lt
  have hltT : EvE Gen.prog ⟨lc, m, false⟩ npLtEnd (boolVal true) := by
    have hb : decide (off < e) = true := decide_eq_true hlt
    simpa [hb] using hltEv
  have hEq := np_evByteEq4 (lc := lc) (m := m) (pb := pb) (off := off) (k := 46)
    (pblk := pblk) (c := c) h4 hmI (by omega) hbyte (by decide)
  have hand := evLandBool (loc := lc) (m := m) (ro := false)
    (aE := npLtEnd) (bE := npByteCmp .eq 46) (a := true) (b := decide (c.toNat = 46))
    hltT hEq
  simpa [npDotCond] using hand

private theorem np_evDotF {lc : Locals} {m : Mem} {pp pb e off : Nat} {V : PV}
    (h0 : lc 0 = some (.ptr pp 0)) (hmP : m pp = some V.enc) (hW : V.WF)
    (hEnd : EndAt V pb e) (hpb : pb < 4294967295) (he32 : e < 4294967296)
    (h4 : lc 4 = some (.ptr pb off)) (h4lt : off < 4294967296)
    (hge : e ≤ off) :
    EvE Gen.prog ⟨lc, m, false⟩ npDotCond (boolVal false) := by
  have hltEv := np_evPtrLt4 (lc := lc) (m := m) (pp := pp) (pb := pb) (e := e) (V := V)
    (off := off) h0 hmP hW hEnd hpb he32 h4 h4lt
  have hnot : ¬ (off < e) := by omega
  have hltF : EvE Gen.prog ⟨lc, m, false⟩ npLtEnd (boolVal false) := by
    simpa [hnot] using hltEv
  have hand := EvE.land_false (p := Gen.prog) (s := ⟨lc, m, false⟩)
    (b := npByteCmp .eq 46) hltF (truthy_boolVal false)
  simpa [npDotCond] using hand

private theorem np_evExpCondT {lc : Locals} {m : Mem} {pp pb e off : Nat} {V : PV}
    {pblk : Block} {c : UInt8}
    (h0 : lc 0 = some (.ptr pp 0)) (hmP : m pp = some V.enc) (hW : V.WF)
    (hEnd : EndAt V pb e) (hpb : pb < 4294967295) (he32 : e < 4294967296)
    (h4 : lc 4 = some (.ptr pb off)) (h4lt : off < 4294967296)
    (he : e ≤ pblk.length) (hmI : m pb = some pblk) (hlt : off < e) (hbyte : pblk[off]? = some c) :
    EvE Gen.prog ⟨lc, m, false⟩ npExpCond
      (boolVal (decide (c.toNat = 101) || decide (c.toNat = 69))) := by
  have hltEv := np_evPtrLt4 (lc := lc) (m := m) (pp := pp) (pb := pb) (e := e) (V := V)
    (off := off) h0 hmP hW hEnd hpb he32 h4 h4lt
  have hltT : EvE Gen.prog ⟨lc, m, false⟩ npLtEnd (boolVal true) := by
    have hb : decide (off < e) = true := decide_eq_true hlt
    simpa [hb] using hltEv
  have h101 := np_evByteEq4 (lc := lc) (m := m) (pb := pb) (off := off) (k := 101)
    (pblk := pblk) (c := c) h4 hmI (by omega) hbyte (by decide)
  have h69 := np_evByteEq4 (lc := lc) (m := m) (pb := pb) (off := off) (k := 69)
    (pblk := pblk) (c := c) h4 hmI (by omega) hbyte (by decide)
  have hor := evLorBool (loc := lc) (m := m) (ro := false)
    (aE := npByteCmp .eq 101) (bE := npByteCmp .eq 69)
    (a := decide (c.toNat = 101)) (b := decide (c.toNat = 69)) h101 h69
  have hand := evLandBool (loc := lc) (m := m) (ro := false)
    (aE := npLtEnd) (bE := .lor (npByteCmp .eq 101) (npByteCmp .eq 69))
    (a := true) (b := decide (c.toNat = 101) || decide (c.toNat = 69)) hltT hor
  simpa [npExpCond] using hand

private theorem np_evExpCondF {lc : Locals} {m : Mem} {pp pb e off : Nat} {V : PV}
    (h0 : lc 0 = some (.ptr pp 0)) (hmP : m pp = some V.enc) (hW : V.WF)
    (hEnd : EndAt V pb e) (hpb : pb < 4294967295) (he32 : e < 4294967296)
    (h4 : lc 4 = some (.ptr pb off)) (h4lt : off < 4294967296)
    (hge : e ≤ off) :
    EvE Gen.prog ⟨lc, m, false⟩ npExpCond (boolVal false) := by
  have hltEv := np_evPtrLt4 (lc := lc) (m := m) (pp := pp) (pb := pb) (e := e) (V := V)
    (off := off) h0 hmP hW hEnd hpb he32 h4 h4lt
  have hnot : ¬ (off < e) := by omega
  have hltF : EvE Gen.prog ⟨lc, m, false⟩ npLtEnd (boolVal false) := by
    simpa [hnot] using hltEv
  have hand := EvE.land_false (p := Gen.prog) (s := ⟨lc, m, false⟩)
    (b := .lor (npByteCmp .eq 101) (npByteCmp .eq 69)) hltF (truthy_boolVal false)
  simpa [npExpCond] using hand

private theorem np_evExpSignT {lc : Locals} {m : Mem} {pp pb e off : Nat} {V : PV}
    {pblk : Block} {c : UInt8}
    (h0 : lc 0 = some (.ptr pp 0)) (hmP : m pp = some V.enc) (hW : V.WF)
    (hEnd : EndAt V pb e) (hpb : pb < 4294967295) (he32 : e < 4294967296)
    (h4 : lc 4 = some (.ptr pb off)) (h4lt : off < 4294967296)
    (he : e ≤ pblk.length) (hmI : m pb = some pblk) (hlt : off < e) (hbyte : pblk[off]? = some c) :
    EvE Gen.prog ⟨lc, m, false⟩ npExpSignCond
      (boolVal (decide (c.toNat = 43) || decide (c.toNat = 45))) := by
  have hltEv := np_evPtrLt4 (lc := lc) (m := m) (pp := pp) (pb := pb) (e := e) (V := V)
    (off := off) h0 hmP hW hEnd hpb he32 h4 h4lt
  have hltT : EvE Gen.prog ⟨lc, m, false⟩ npLtEnd (boolVal true) := by
    have hb : decide (off < e) = true := decide_eq_true hlt
    simpa [hb] using hltEv
  have h43 := np_evByteEq4 (lc := lc) (m := m) (pb := pb) (off := off) (k := 43)
    (pblk := pblk) (c := c) h4 hmI (by omega) hbyte (by decide)
  have h45 := np_evByteEq4 (lc := lc) (m := m) (pb := pb) (off := off) (k := 45)
    (pblk := pblk) (c := c) h4 hmI (by omega) hbyte (by decide)
  have hor := evLorBool (loc := lc) (m := m) (ro := false)
    (aE := npByteCmp .eq 43) (bE := npByteCmp .eq 45)
    (a := decide (c.toNat = 43)) (b := decide (c.toNat = 45)) h43 h45
  have hand := evLandBool (loc := lc) (m := m) (ro := false)
    (aE := npLtEnd) (bE := .lor (npByteCmp .eq 43) (npByteCmp .eq 45))
    (a := true) (b := decide (c.toNat = 43) || decide (c.toNat = 45)) hltT hor
  simpa [npExpSignCond] using hand

private theorem np_evExpSignF {lc : Locals} {m : Mem} {pp pb e off : Nat} {V : PV}
    (h0 : lc 0 = some (.ptr pp 0)) (hmP : m pp = some V.enc) (hW : V.WF)
    (hEnd : EndAt V pb e) (hpb : pb < 4294967295) (he32 : e < 4294967296)
    (h4 : lc 4 = some (.ptr pb off)) (h4lt : off < 4294967296)
    (hge : e ≤ off) :
    EvE Gen.prog ⟨lc, m, false⟩ npExpSignCond (boolVal false) := by
  have hltEv := np_evPtrLt4 (lc := lc) (m := m) (pp := pp) (pb := pb) (e := e) (V := V)
    (off := off) h0 hmP hW hEnd hpb he32 h4 h4lt
  have hnot : ¬ (off < e) := by omega
  have hltF : EvE Gen.prog ⟨lc, m, false⟩ npLtEnd (boolVal false) := by
    simpa [hnot] using hltEv
  have hand := EvE.land_false (p := Gen.prog) (s := ⟨lc, m, false⟩)
    (b := .lor (npByteCmp .eq 43) (npByteCmp .eq 45)) hltF (truthy_boolVal false)
  simpa [npExpSignCond] using hand

private theorem np_evZeroT {lc : Locals} {m : Mem} {pb off : Nat} {pblk : Block} {c : UInt8}
    (h4 : lc 4 = some (.ptr pb off)) (hm : m pb = some pblk) (ho : off < pblk.length)
    (hc : pblk[off]? = some c) :
    EvE Gen.prog ⟨lc, m, false⟩ npZeroCond (boolVal (decide (c.toNat = 48))) :=
  np_evByteEq4 h4 hm ho hc (by decide : 48 < 128)

private theorem np_evFirstDigitCond {lc : Locals} {m : Mem} {pb off : Nat} {pblk : Block}
    {c : UInt8} (h4 : lc 4 = some (.ptr pb off)) (hm : m pb = some pblk)
    (ho : off < pblk.length) (hc : pblk[off]? = some c) :
    EvE Gen.prog ⟨lc, m, false⟩ npFirstDigitCond
      (boolVal (decide (49 ≤ c.toNat ∧ c.toNat ≤ 57))) := by
  have hge := np_evByteGe4 (lc := lc) (m := m) (pb := pb) (off := off) (k := 49)
    (pblk := pblk) (c := c) h4 hm ho hc (by decide)
  have hle := np_evByteLe4 (lc := lc) (m := m) (pb := pb) (off := off) (k := 57)
    (pblk := pblk) (c := c) h4 hm ho hc (by decide)
  have hand := evLandBool (loc := lc) (m := m) (ro := false)
    (aE := npByteCmp .ge 49) (bE := npByteCmp .le 57)
    (a := decide (IntTy.i32.toInt (byteI32 c) ≥ (49 : Int)))
    (b := decide (IntTy.i32.toInt (byteI32 c) ≤ (57 : Int))) hge hle
  have hiff := byteI32_range_iff c 49 57 (by decide) (by decide)
  have hdec : (decide (IntTy.i32.toInt (byteI32 c) ≥ (49 : Int)) &&
      decide (IntTy.i32.toInt (byteI32 c) ≤ (57 : Int))) =
      decide (49 ≤ c.toNat ∧ c.toNat ≤ 57) := by
    rw [decide_and_eq]
    exact decide_eq_decide.mpr hiff
  have hand' := hand
  rw [show (decide (IntTy.i32.toInt (byteI32 c) ≥ (49 : Int)) &&
      decide (IntTy.i32.toInt (byteI32 c) ≤ (57 : Int))) =
      decide (49 ≤ c.toNat ∧ c.toNat ≤ 57) from hdec] at hand'
  simpa [npFirstDigitCond] using hand'

private theorem np_evBadDigitGe {lc : Locals} {m : Mem} {pp pb e off : Nat} {V : PV}
    (h0 : lc 0 = some (.ptr pp 0)) (hmP : m pp = some V.enc) (hW : V.WF)
    (hEnd : EndAt V pb e) (hpb : pb < 4294967295) (he32 : e < 4294967296)
    (h4 : lc 4 = some (.ptr pb off)) (h4lt : off < 4294967296)
    (hge : e ≤ off) :
    EvE Gen.prog ⟨lc, m, false⟩ npBadDigitCond (boolVal true) := by
  have hgeEv := np_evPtrGe4 (lc := lc) (m := m) (pp := pp) (pb := pb) (e := e) (V := V)
    h0 hmP hW hEnd hpb he32 h4
  have hgeT : EvE Gen.prog ⟨lc, m, false⟩ npGeEnd (boolVal true) := by
    have hb : decide (off ≥ e) = true := decide_eq_true hge
    simpa [hb] using hgeEv
  have hleft : EvE Gen.prog ⟨lc, m, false⟩
      (.lor npGeEnd (npByteCmp .lt 48)) (boolVal true) :=
    EvE.lor_true (b := npByteCmp .lt 48) hgeT (truthy_boolVal true)
  have houter : EvE Gen.prog ⟨lc, m, false⟩ npBadDigitCond (boolVal true) :=
    EvE.lor_true (b := npByteCmp .gt 57) hleft (truthy_boolVal true)
  simpa [npBadDigitCond] using houter

private theorem np_evBadDigitAt {lc : Locals} {m : Mem} {pp pb e off : Nat} {V : PV}
    {pblk : Block} {c : UInt8}
    (h0 : lc 0 = some (.ptr pp 0)) (hmP : m pp = some V.enc) (hW : V.WF)
    (hEnd : EndAt V pb e) (hpb : pb < 4294967295) (he32 : e < 4294967296)
    (h4 : lc 4 = some (.ptr pb off)) (h4lt : off < 4294967296)
    (he : e ≤ pblk.length) (hmI : m pb = some pblk) (hlt : off < e) (hbyte : pblk[off]? = some c) :
    EvE Gen.prog ⟨lc, m, false⟩ npBadDigitCond
      (boolVal (decide (c.toNat < 48 ∨ c.toNat > 57))) := by
  have ho : off < pblk.length := by omega
  have hgeEv := np_evPtrGe4 (lc := lc) (m := m) (pp := pp) (pb := pb) (e := e) (V := V)
    h0 hmP hW hEnd hpb he32 h4
  have hgeF : EvE Gen.prog ⟨lc, m, false⟩ npGeEnd (boolVal false) := by
    have hnot : ¬ (off ≥ e) := by omega
    simpa [hnot] using hgeEv
  have hltE := np_evByteLt4 (lc := lc) (m := m) (pb := pb) (off := off) (k := 48)
    (pblk := pblk) (c := c) h4 hmI ho hbyte (by decide)
  have hgtE := np_evByteGt4 (lc := lc) (m := m) (pb := pb) (off := off) (k := 57)
    (pblk := pblk) (c := c) h4 hmI ho hbyte (by decide)
  have hbad : (decide (IntTy.i32.toInt (byteI32 c) < (48 : Int)) ||
      decide (IntTy.i32.toInt (byteI32 c) > (57 : Int))) =
      decide (c.toNat < 48 ∨ c.toNat > 57) := badByte_bool c
  by_cases hb1 : IntTy.i32.toInt (byteI32 c) < (48 : Int)
  · have hltT : EvE Gen.prog ⟨lc, m, false⟩ (npByteCmp .lt 48) (boolVal true) := by
      simpa [hb1] using hltE
    have hinner : EvE Gen.prog ⟨lc, m, false⟩
        (.lor npGeEnd (npByteCmp .lt 48)) (boolVal true) :=
      EvE.lor_false hgeF (truthy_boolVal false) hltT (truthy_boolVal true)
    have houter : EvE Gen.prog ⟨lc, m, false⟩ npBadDigitCond (boolVal true) :=
      EvE.lor_true (b := npByteCmp .gt 57) hinner (truthy_boolVal true)
    have hR : decide (c.toNat < 48 ∨ c.toNat > 57) = true := by
      rw [← hbad]; simp [hb1]
    simpa [npBadDigitCond, hR] using houter
  · have hltF : EvE Gen.prog ⟨lc, m, false⟩ (npByteCmp .lt 48) (boolVal false) := by
      have hb1' : ¬ (IntTy.i32.toInt (byteI32 c) < (48 : Int)) := hb1
      simpa [hb1'] using hltE
    have hinner : EvE Gen.prog ⟨lc, m, false⟩
        (.lor npGeEnd (npByteCmp .lt 48)) (boolVal false) :=
      EvE.lor_false hgeF (truthy_boolVal false) hltF (truthy_boolVal false)
    by_cases hb2 : IntTy.i32.toInt (byteI32 c) > (57 : Int)
    · have hgtT : EvE Gen.prog ⟨lc, m, false⟩ (npByteCmp .gt 57) (boolVal true) := by
        simpa [hb2] using hgtE
      have houter : EvE Gen.prog ⟨lc, m, false⟩ npBadDigitCond (boolVal true) :=
        EvE.lor_false hinner (truthy_boolVal false) hgtT (truthy_boolVal true)
      have hR : decide (c.toNat < 48 ∨ c.toNat > 57) = true := by
        rw [← hbad]; simp [hb1, hb2]
      simpa [npBadDigitCond, hR] using houter
    · have hgtF : EvE Gen.prog ⟨lc, m, false⟩ (npByteCmp .gt 57) (boolVal false) := by
        have hb2' : ¬ (IntTy.i32.toInt (byteI32 c) > (57 : Int)) := hb2
        simpa [hb2'] using hgtE
      have houter : EvE Gen.prog ⟨lc, m, false⟩ npBadDigitCond (boolVal false) :=
        EvE.lor_false hinner (truthy_boolVal false) hgtF (truthy_boolVal false)
      have hR : decide (c.toNat < 48 ∨ c.toNat > 57) = false := by
        rw [← hbad]; simp [hb1, hb2]
      simpa [npBadDigitCond, hR] using houter

private theorem np_evLoopT {lc : Locals} {m : Mem} {pp pb e off : Nat} {V : PV}
    {pblk : Block} {c : UInt8}
    (h0 : lc 0 = some (.ptr pp 0)) (hmP : m pp = some V.enc) (hW : V.WF)
    (hEnd : EndAt V pb e) (hpb : pb < 4294967295) (he32 : e < 4294967296)
    (h4 : lc 4 = some (.ptr pb off)) (h4lt : off < 4294967296)
    (he : e ≤ pblk.length) (hmI : m pb = some pblk) (hlt : off < e) (hbyte : pblk[off]? = some c) :
    EvE Gen.prog ⟨lc, m, false⟩ npLoopCond (boolVal (isDigit c)) := by
  have hltEv := np_evPtrLt4 (lc := lc) (m := m) (pp := pp) (pb := pb) (e := e) (V := V)
    (off := off) h0 hmP hW hEnd hpb he32 h4 h4lt
  have hltT : EvE Gen.prog ⟨lc, m, false⟩ npLtEnd (boolVal true) := by
    have hb : decide (off < e) = true := decide_eq_true hlt
    simpa [hb] using hltEv
  have hge := np_evByteGe4 (lc := lc) (m := m) (pb := pb) (off := off) (k := 48)
    (pblk := pblk) (c := c) h4 hmI (by omega) hbyte (by decide)
  have hle := np_evByteLe4 (lc := lc) (m := m) (pb := pb) (off := off) (k := 57)
    (pblk := pblk) (c := c) h4 hmI (by omega) hbyte (by decide)
  have h1 := evLandBool (loc := lc) (m := m) (ro := false)
    (aE := npLtEnd) (bE := npByteCmp .ge 48) (a := true)
    (b := decide (IntTy.i32.toInt (byteI32 c) ≥ (48 : Int))) hltT hge
  have h2 := evLandBool (loc := lc) (m := m) (ro := false)
    (aE := .land npLtEnd (npByteCmp .ge 48)) (bE := npByteCmp .le 57)
    (a := true && decide (IntTy.i32.toInt (byteI32 c) ≥ (48 : Int)))
    (b := decide (IntTy.i32.toInt (byteI32 c) ≤ (57 : Int))) h1 hle
  have h2' : EvE Gen.prog ⟨lc, m, false⟩ npLoopCond
      (boolVal (((true && decide (IntTy.i32.toInt (byteI32 c) ≥ (48 : Int))) &&
        decide (IntTy.i32.toInt (byteI32 c) ≤ (57 : Int))))) := by
    simpa [npLoopCond] using h2
  have hbool : ((true && decide (IntTy.i32.toInt (byteI32 c) ≥ (48 : Int))) &&
      decide (IntTy.i32.toInt (byteI32 c) ≤ (57 : Int))) = isDigit c := by
    rw [Bool.true_and]
    exact isDigit_eq_byte c
  rw [hbool] at h2'
  exact h2'

private theorem np_evLoopF {lc : Locals} {m : Mem} {pp pb e off : Nat} {V : PV}
    (h0 : lc 0 = some (.ptr pp 0)) (hmP : m pp = some V.enc) (hW : V.WF)
    (hEnd : EndAt V pb e) (hpb : pb < 4294967295) (he32 : e < 4294967296)
    (h4 : lc 4 = some (.ptr pb off)) (h4lt : off < 4294967296)
    (hge : e ≤ off) :
    EvE Gen.prog ⟨lc, m, false⟩ npLoopCond (boolVal false) := by
  have hltEv := np_evPtrLt4 (lc := lc) (m := m) (pp := pp) (pb := pb) (e := e) (V := V)
    (off := off) h0 hmP hW hEnd hpb he32 h4 h4lt
  have hnot : ¬ (off < e) := by omega
  have hltF : EvE Gen.prog ⟨lc, m, false⟩ npLtEnd (boolVal false) := by
    simpa [hnot] using hltEv
  have h1 := EvE.land_false (p := Gen.prog) (s := ⟨lc, m, false⟩)
    (b := npByteCmp .ge 48) hltF (truthy_boolVal false)
  have h2 := EvE.land_false (p := Gen.prog) (s := ⟨lc, m, false⟩)
    (b := npByteCmp .le 57) h1 (truthy_boolVal false)
  simpa [npLoopCond] using h2

/-! ## Digit-run loop -/

private theorem npLocals_upd_eq_self {l : Locals} {i : Nat} {v : Val} (h : l i = some v) :
    l.upd i v = l := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [Locals.upd, h]
  · simp [Locals.upd, hj]

private theorem np_loop_aux (cs : Bytes) :
    ∀ (lc : Locals) (m : Mem) (pp pb e off : Nat) (pblk : Block) (V : PV),
      lc 0 = some (.ptr pp 0) → m pp = some V.enc → V.WF →
      EndAt V pb e → pb < 4294967295 → e < 4294967296 →
      lc 4 = some (.ptr pb off) → off < 4294967296 →
      m pb = some pblk → e ≤ pblk.length → off ≤ e →
      cs = List.take (e - off) (List.drop off pblk) →
      ExS Gen.prog ⟨lc, m, false⟩ (.loop npLoopBody .skip) .normal
        ⟨lc.upd 4 (.ptr pb (off + (takeDigits cs).1.length)), m, false⟩ := by
  induction cs with
  | nil =>
    intro lc m pp pb e off pblk V h0 hmP hW hEnd hpb he32 h4 h4lt hmI he hoff hcs
    have hlen := take_drop_length_eq pblk off e hoff he
    have hzero : e - off = 0 := by
      have hlen' : (List.take (e - off) (List.drop off pblk)).length = e - off := hlen
      rw [← hcs] at hlen'
      simpa using hlen'.symm
    have hoe : off = e := by omega
    have hcond := np_evLoopF (lc := lc) (m := m) (pp := pp) (pb := pb) (e := e)
      (off := off) (V := V) (h0 := h0) (hmP := hmP) (hW := hW) (hEnd := hEnd)
      (hpb := hpb) (he32 := he32) (h4 := h4) (h4lt := h4lt) (by omega)
    have hbrk : ExS Gen.prog ⟨lc, m, false⟩ npLoopBody .brk ⟨lc, m, false⟩ := by
      have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (c := npLoopCond) (a := npSetP) (b := .brk) (vc := boolVal false) (bc := false)
        hcond (truthy_boolVal false) (ExS.brk (p := Gen.prog) (s := ⟨lc, m, false⟩))
      simpa [npLoopBody] using h
    have hloop := ExS.loop_brk (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (body := npLoopBody) (step := .skip) hbrk
    have hupd : lc.upd 4 (.ptr pb off) = lc := npLocals_upd_eq_self h4
    have htarget : ExS Gen.prog ⟨lc, m, false⟩ (.loop npLoopBody .skip) .normal
        ⟨lc.upd 4 (.ptr pb (off + (takeDigits []).1.length)), m, false⟩ := by
      simpa [hupd, takeDigits] using hloop
    exact htarget
  | cons c rest ih =>
    intro lc m pp pb e off pblk V h0 hmP hW hEnd hpb he32 h4 h4lt hmI he hoff hcs
    have hlen := take_drop_length_eq pblk off e hoff he
    have hcslen : (c :: rest).length = e - off := by
      rw [hcs]; exact hlen
    simp only [List.length_cons] at hcslen
    have hlt : off < e := by omega
    obtain ⟨hbyte, hrest⟩ := take_drop_cons_decomp pblk off e c rest hlt he hcs.symm
    have hofflt32 : off < 4294967296 := by omega
    have hoff1lt32 : off + 1 < 4294967296 := by omega
    have hcond := np_evLoopT (lc := lc) (m := m) (pp := pp) (pb := pb) (e := e)
      (off := off) (V := V) (pblk := pblk) (c := c)
      h0 hmP hW hEnd hpb he32 h4 h4lt he hmI hlt hbyte
    by_cases hdig : isDigit c = true
    · -- consume a digit
      have hcondT : EvE Gen.prog ⟨lc, m, false⟩ npLoopCond (boolVal true) := by
        simpa [hdig] using hcond
      let lc1 := lc.upd 4 (.ptr pb (off + 1))
      have hset : ExS Gen.prog ⟨lc, m, false⟩ npSetP .normal ⟨lc1, m, false⟩ :=
        np_exsSetP (lc := lc) (m := m) (pb := pb) (pblk := pblk) (off := off) h4 hmI (by omega)
      have hbody : ExS Gen.prog ⟨lc, m, false⟩ npLoopBody .normal ⟨lc1, m, false⟩ := by
        have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (c := npLoopCond) (a := npSetP) (b := .brk) (vc := boolVal true) (bc := true)
          hcondT (truthy_boolVal true) hset
        simpa [npLoopBody] using h
      have h04 : lc1 0 = some (.ptr pp 0) := by
        simpa [lc1, Locals.upd] using h0
      have h14 : lc1 4 = some (.ptr pb (off + 1)) := by simp [lc1]
      have hmP' : m pp = some V.enc := hmP
      have hmI' : m pb = some pblk := hmI
      have hrec := ih lc1 m pp pb e (off + 1) pblk V h04 hmP' hW hEnd hpb he32 h14
        hoff1lt32 hmI' he (by omega) hrest
      have hrec' : ExS Gen.prog ⟨lc1, m, false⟩ (.loop npLoopBody .skip) .normal
          ⟨lc.upd 4 (.ptr pb (off + 1 + (takeDigits rest).1.length)), m, false⟩ := by
        have hupd : lc1.upd 4 (.ptr pb (off + 1 + (takeDigits rest).1.length)) =
            lc.upd 4 (.ptr pb (off + 1 + (takeDigits rest).1.length)) := by
          simpa [lc1] using (Locals.upd_upd lc 4 (.ptr pb (off + 1))
            (.ptr pb (off + 1 + (takeDigits rest).1.length)))
        simpa [hupd] using hrec
      have hstep := ExS.loop_next (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (body := npLoopBody) (step := .skip) (o := .normal)
        (s1 := ⟨lc1, m, false⟩) (s2 := ⟨lc1, m, false⟩)
        hbody (Or.inl rfl) (ExS.skip (p := Gen.prog) (s := ⟨lc1, m, false⟩)) hrec'
      have htake1 : (takeDigits (c :: rest)).1 = c :: (takeDigits rest).1 := by
        simp [takeDigits, hdig]
      have hlenEq : off + (takeDigits (c :: rest)).1.length =
          off + 1 + (takeDigits rest).1.length := by
        rw [htake1, List.length_cons]; omega
      have hfin : lc.upd 4 (.ptr pb (off + (takeDigits (c :: rest)).1.length)) =
          lc.upd 4 (.ptr pb (off + 1 + (takeDigits rest).1.length)) := by
        rw [hlenEq]
      have hstep' : ExS Gen.prog ⟨lc, m, false⟩ (.loop npLoopBody .skip) .normal
          ⟨lc.upd 4 (.ptr pb (off + (takeDigits (c :: rest)).1.length)), m, false⟩ := by
        simpa [hfin] using hstep
      exact hstep'
    · -- stop at a non-digit
      have hdigFalse : isDigit c = false := by
        cases hb : isDigit c with
        | false => rfl
        | true => exact absurd hb hdig
      have hcondF : EvE Gen.prog ⟨lc, m, false⟩ npLoopCond (boolVal false) := by
        simpa [hdigFalse] using hcond
      have hbrk : ExS Gen.prog ⟨lc, m, false⟩ npLoopBody .brk ⟨lc, m, false⟩ := by
        have h := ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (c := npLoopCond) (a := npSetP) (b := .brk) (vc := boolVal false) (bc := false)
          hcondF (truthy_boolVal false) (ExS.brk (p := Gen.prog) (s := ⟨lc, m, false⟩))
        simpa [npLoopBody] using h
      have hloop := ExS.loop_brk (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (body := npLoopBody) (step := .skip) hbrk
      have htake1 : (takeDigits (c :: rest)).1 = [] := by
        simp [takeDigits, hdigFalse]
      have hupd : lc.upd 4 (.ptr pb (off + (takeDigits (c :: rest)).1.length)) =
          lc.upd 4 (.ptr pb off) := by
        rw [htake1]; simp
      have heq : lc.upd 4 (.ptr pb off) = lc := npLocals_upd_eq_self h4
      have hloop' : ExS Gen.prog ⟨lc, m, false⟩ (.loop npLoopBody .skip) .normal
          ⟨lc.upd 4 (.ptr pb (off + (takeDigits (c :: rest)).1.length)), m, false⟩ := by
        simpa [hupd, heq] using hloop
      exact hloop'

private theorem np_loop_exs {lc : Locals} {m : Mem} {pp pb e off : Nat} {pblk : Block} {V : PV}
    (h0 : lc 0 = some (.ptr pp 0)) (hmP : m pp = some V.enc) (hW : V.WF)
    (hEnd : EndAt V pb e) (hpb : pb < 4294967295) (he32 : e < 4294967296)
    (h4 : lc 4 = some (.ptr pb off)) (h4lt : off < 4294967296)
    (hmI : m pb = some pblk) (he : e ≤ pblk.length) (hoff : off ≤ e) :
    let ds := List.take (e - off) (List.drop off pblk)
    ExS Gen.prog ⟨lc, m, false⟩ (.loop npLoopBody .skip) .normal
      ⟨lc.upd 4 (.ptr pb (off + (takeDigits ds).1.length)), m, false⟩ :=
  np_loop_aux (List.take (e - off) (List.drop off pblk)) lc m pp pb e off pblk V
    h0 hmP hW hEnd hpb he32 h4 h4lt hmI he hoff rfl

/-! ## Parser error helper -/

private def npSuffix (inp : Bytes) (e q : Nat) : Bytes :=
  List.take (e - q) (List.drop q inp)

private def npErrV (V : PV) (pb k0 : Nat) : PV :=
  { V with err := if V.err = 0 then ptrPack (.ptr pb k0) else V.err }

private theorem np_error_exs {lc : Locals} {m : Mem} {pp pb k0 : Nat} {V : PV}
    (h0 : lc 0 = some (.ptr pp 0)) (hmP : m pp = some V.enc) (hW : V.WF)
    (hE : ErrOK pb V) (hCur : CurAt V pb k0) (hpb : pb < 4294967295)
    (hk0 : k0 < 4294967296) :
    ExS Gen.prog ⟨lc, m, false⟩ npErrStmt (.ret (some (.int IntTy.i32 0)))
      ⟨lc, m.upd pp (npErrV V pb k0).enc, false⟩ := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩
      ([.var 0, .load .ptr (.field (.var 0) 0)] : List Expr) [.ptr pp 0, .ptr pb k0] :=
    EvArgs.cons (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) (i := 0) h0)
      (EvArgs.cons
        (np_evParserCur (lc := lc) (m := m) (pp := pp) (pb := pb) (k0 := k0) (V := V)
          h0 hmP hW hCur hpb hk0)
        EvArgs.nil)
  have hcall := set_error_call (lc := lc) (m := m)
    (args := [.var 0, .load .ptr (.field (.var 0) 0)])
    (pp := pp) (V := V) (pb := pb) (k := k0) hmP hW hE hpb hk0 hargs
  have hret : ExS Gen.prog ⟨lc, m.upd pp (npErrV V pb k0).enc, false⟩
      (npRet 0) (.ret (some (.int IntTy.i32 0)))
      ⟨lc, m.upd pp (npErrV V pb k0).enc, false⟩ :=
    ExS.ret (p := Gen.prog) (s := ⟨lc, m.upd pp (npErrV V pb k0).enc, false⟩)
      (EvE.const (p := Gen.prog) (s := ⟨lc, m.upd pp (npErrV V pb k0).enc, false⟩) _)
  have h := ExS.seq (p := Gen.prog) (s := ⟨lc, m, false⟩) hcall hret
  simpa [npErrStmt, npRet, npCurLoad] using h

private theorem np_evLnotFalse0 {lc : Locals} {m : Mem} {e : Expr}
    (h : EvE Gen.prog ⟨lc, m, false⟩ e (.int IntTy.i32 0)) :
    EvE Gen.prog ⟨lc, m, false⟩ (.un .lnot ⟨32, true⟩ e) (boolVal true) := by
  have := evLnotI32ZeroOne lc m e 0 (Or.inl rfl) h
  exact this

private theorem np_evLnotFalse1 {lc : Locals} {m : Mem} {e : Expr}
    (h : EvE Gen.prog ⟨lc, m, false⟩ e (.int IntTy.i32 1)) :
    EvE Gen.prog ⟨lc, m, false⟩ (.un .lnot ⟨32, true⟩ e) (boolVal false) := by
  have := evLnotI32ZeroOne lc m e 1 (Or.inr rfl) h
  exact this

/-! ## Exponent digit tail -/

private theorem np_exp_bad_exs
    {lc : Locals} {m : Mem} {pp pb : Nat} {inp : Bytes} {V : PV} {e k0 p1 : Nat}
    (h0 : lc 0 = some (.ptr pp 0)) (hmP : m pp = some V.enc) (hW : V.WF)
    (hE : ErrOK pb V) (hCur : CurAt V pb k0)
    (hEnd : EndAt V pb e) (hpb : pb < 4294967295) (he32 : e < 4294967296)
    (hmI : m pb = some inp) (he : e ≤ inp.length)
    (h4 : lc 4 = some (.ptr pb p1)) (h4lt : p1 < 4294967296) (hp1 : p1 ≤ e)
    (hk0 : k0 < 4294967296)
    (htd : (takeDigits (npSuffix inp e p1)).1 = []) :
    ∃ lc', ExS Gen.prog ⟨lc, m, false⟩
      (.seq (.ite npBadDigitCond npErrStmt .skip) (.loop npLoopBody .skip))
      (.ret (some (.int IntTy.i32 0)))
      ⟨lc', m.upd pp (npErrV V pb k0).enc, false⟩ := by
  have hbadT : EvE Gen.prog ⟨lc, m, false⟩ npBadDigitCond (boolVal true) := by
    by_cases hlt : p1 < e
    · have hlen : (npSuffix inp e p1).length = e - p1 :=
        take_drop_length_eq inp p1 e hp1 he
      have hne : npSuffix inp e p1 ≠ [] := by
        intro hnil
        have : (npSuffix inp e p1).length = 0 := by rw [hnil]; rfl
        omega
      cases hs : npSuffix inp e p1 with
      | nil => exact absurd hs hne
      | cons c cs =>
        have hcslen : (c :: cs).length = e - p1 := by rw [← hs]; exact hlen
        simp only [List.length_cons] at hcslen
        have hbyte : inp[p1]? = some c := by
          have hcs' : npSuffix inp e p1 = c :: cs := hs
          have hlt' : p1 < e := hlt
          have := (take_drop_cons_decomp inp p1 e c cs hlt' he hcs').1
          exact this
        have hdigFalse : isDigit c = false := by
          cases hd : isDigit c with
          | false => rfl
          | true =>
            have : (takeDigits (c :: cs)).1 = c :: (takeDigits cs).1 := by
              simp [takeDigits, hd]
            rw [hs] at htd
            rw [this] at htd
            cases htd
        have hbadAt := np_evBadDigitAt (lc := lc) (m := m) (pp := pp) (pb := pb)
          (e := e) (off := p1) (V := V) (pblk := inp) (c := c)
          h0 hmP hW hEnd hpb he32 h4 h4lt he hmI hlt hbyte
        have hdec : decide (c.toNat < 48 ∨ c.toNat > 57) = true := by
          have his : isDigit c = decide (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) := rfl
          simp only [isDigit] at hdigFalse
          have hnot : ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57) := by
            simpa [isDigit] using hdigFalse
          have : c.toNat < 48 ∨ c.toNat > 57 := by omega
          simp [this]
        have hbad' : EvE Gen.prog ⟨lc, m, false⟩ npBadDigitCond (boolVal true) := by
          simpa [hdec] using hbadAt
        exact hbad'
    · have hge : e ≤ p1 := by omega
      exact np_evBadDigitGe (lc := lc) (m := m) (pp := pp) (pb := pb) (e := e)
        (off := p1) (V := V) h0 hmP hW hEnd hpb he32 h4 h4lt hge
  have hErr := np_error_exs (lc := lc) (m := m) (pp := pp) (pb := pb) (k0 := k0) (V := V)
    h0 hmP hW hE hCur hpb hk0
  have hite : ExS Gen.prog ⟨lc, m, false⟩
      (.ite npBadDigitCond npErrStmt .skip)
      (.ret (some (.int IntTy.i32 0)))
      ⟨lc, m.upd pp (npErrV V pb k0).enc, false⟩ :=
    ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
      (c := npBadDigitCond) (a := npErrStmt) (b := .skip)
      (vc := boolVal true) (bc := true) hbadT (truthy_boolVal true) hErr
  have hseq := ExS.seq_ret (p := Gen.prog) (s := ⟨lc, m, false⟩)
    (a := .ite npBadDigitCond npErrStmt .skip) (b := .loop npLoopBody .skip) hite
  exact ⟨lc, hseq⟩

private theorem np_exp_loop_exs
    {lc : Locals} {m : Mem} {pp pb : Nat} {inp : Bytes} {V : PV} {e k0 p1 : Nat}
    (h0 : lc 0 = some (.ptr pp 0)) (hmP : m pp = some V.enc) (hW : V.WF)
    (hE : ErrOK pb V) (hCur : CurAt V pb k0)
    (hEnd : EndAt V pb e) (hpb : pb < 4294967295) (he32 : e < 4294967296)
    (hmI : m pb = some inp) (he : e ≤ inp.length)
    (h4 : lc 4 = some (.ptr pb p1)) (h4lt : p1 < 4294967296) (hp1 : p1 ≤ e)
    (hne : (takeDigits (npSuffix inp e p1)).1 ≠ []) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.seq (.ite npBadDigitCond npErrStmt .skip) (.loop npLoopBody .skip))
      .normal
      ⟨lc.upd 4 (.ptr pb (p1 + (takeDigits (npSuffix inp e p1)).1.length)), m, false⟩ := by
  cases hs : npSuffix inp e p1 with
  | nil =>
    have htd : (takeDigits (npSuffix inp e p1)).1 = [] := by rw [hs]; rfl
    exact absurd htd hne
  | cons c cs =>
    have hlen : (npSuffix inp e p1).length = e - p1 :=
      take_drop_length_eq inp p1 e hp1 he
    have hslen : (c :: cs).length = e - p1 := by rw [← hs]; exact hlen
    simp only [List.length_cons] at hslen
    have hlt : p1 < e := by omega
    have hbyte : inp[p1]? = some c :=
      (take_drop_cons_decomp inp p1 e c cs hlt he hs).1
    have hdigT : isDigit c = true := by
      cases hd : isDigit c with
      | true => rfl
      | false =>
        have htd : (takeDigits (npSuffix inp e p1)).1 = [] := by
          rw [hs]; simp [takeDigits, hd]
        exact absurd htd hne
    have hbadAt := np_evBadDigitAt (lc := lc) (m := m) (pp := pp) (pb := pb)
      (e := e) (off := p1) (V := V) (pblk := inp) (c := c)
      h0 hmP hW hEnd hpb he32 h4 h4lt he hmI hlt hbyte
    have hdec : decide (c.toNat < 48 ∨ c.toNat > 57) = false := by
      have his : isDigit c = true := hdigT
      simp only [isDigit] at his
      have hrange : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
        simpa [isDigit] using his
      have hnot : ¬ (c.toNat < 48 ∨ c.toNat > 57) := by omega
      simp [hnot]
    have hbadF : EvE Gen.prog ⟨lc, m, false⟩ npBadDigitCond (boolVal false) := by
      simpa [hdec] using hbadAt
    have hskip : ExS Gen.prog ⟨lc, m, false⟩
        (.ite npBadDigitCond npErrStmt .skip) .normal ⟨lc, m, false⟩ :=
      ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (c := npBadDigitCond) (a := npErrStmt) (b := .skip)
        (vc := boolVal false) (bc := false) hbadF (truthy_boolVal false)
        (ExS.skip (p := Gen.prog) (s := ⟨lc, m, false⟩))
    have hloop := np_loop_exs (lc := lc) (m := m) (pp := pp) (pb := pb) (e := e)
      (off := p1) (pblk := inp) (V := V) h0 hmP hW hEnd hpb he32 h4 h4lt hmI he hp1
    dsimp only at hloop
    have hloop' : ExS Gen.prog ⟨lc, m, false⟩ (.loop npLoopBody .skip) .normal
        ⟨lc.upd 4 (.ptr pb (p1 + (takeDigits (npSuffix inp e p1)).1.length)), m, false⟩ := by
      simpa [npSuffix] using hloop
    have hloop'' : ExS Gen.prog ⟨lc, m, false⟩ (.loop npLoopBody .skip) .normal
        ⟨lc.upd 4 (.ptr pb (p1 + (takeDigits (c :: cs)).1.length)), m, false⟩ := by
      simpa [hs] using hloop'
    exact ExS.seq (p := Gen.prog) (s := ⟨lc, m, false⟩) hskip hloop''

private theorem np_exp_sign_tail_exs
    {lc : Locals} {m : Mem} {pp pb : Nat} {inp : Bytes} {V : PV}
    {e k0 p1 : Nat} {cs : Bytes} {c : UInt8}
    (hc : c = 0x65 ∨ c = 0x45)
    (h0 : lc 0 = some (.ptr pp 0)) (hmP : m pp = some V.enc) (hW : V.WF)
    (hE : ErrOK pb V) (hCur : CurAt V pb k0)
    (hEnd : EndAt V pb e) (hpb : pb < 4294967295) (he32 : e < 4294967296)
    (hk0 : k0 < 4294967296)
    (hmI : m pb = some inp) (he : e ≤ inp.length)
    (h4 : lc 4 = some (.ptr pb p1)) (h4lt : p1 < 4294967296) (hp1 : p1 ≤ e)
    (h5 : lc 5 = some (.int IntTy.i32 1))
    (hcs : cs = npSuffix inp e p1) :
    match parseExp (c :: cs) with
    | none =>
      ∃ lc', ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.ite npExpSignCond npSetP .skip)
          (.seq (.ite npBadDigitCond npErrStmt .skip) (.loop npLoopBody .skip)))
        (.ret (some (.int IntTy.i32 0)))
        ⟨lc', m.upd pp (npErrV V pb k0).enc, false⟩
    | some (sgn, ed, rest) =>
      let p := e - rest.length
      ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.ite npExpSignCond npSetP .skip)
          (.seq (.ite npBadDigitCond npErrStmt .skip) (.loop npLoopBody .skip)))
        .normal ⟨lc.upd 4 (.ptr pb p), m, false⟩ := by
  cases cs with
  | nil =>
    have hparse : parseExp (c :: []) = none := parseExp_exp_nil hc
    rw [hparse]
    have hcsq : p1 = e := by
      have hlenS : (npSuffix inp e p1).length = e - p1 :=
        take_drop_length_eq inp p1 e hp1 he
      have hlen0 : ([] : Bytes).length = e - p1 := by rw [hcs]; exact hlenS
      simp at hlen0
      omega
    have hcondF := np_evExpSignF (lc := lc) (m := m) (pp := pp) (pb := pb) (e := e)
      (off := p1) (V := V) h0 hmP hW hEnd hpb he32 h4 h4lt (by omega)
    have hskip : ExS Gen.prog ⟨lc, m, false⟩
        (.ite npExpSignCond npSetP .skip) .normal ⟨lc, m, false⟩ :=
      ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
        (c := npExpSignCond) (a := npSetP) (b := .skip)
        (vc := boolVal false) (bc := false) hcondF (truthy_boolVal false)
        (ExS.skip (p := Gen.prog) (s := ⟨lc, m, false⟩))
    have htd : (takeDigits (npSuffix inp e p1)).1 = [] := by
      have hs : npSuffix inp e p1 = [] := hcs.symm
      rw [hs]; rfl
    obtain ⟨l', ht⟩ := np_exp_bad_exs (lc := lc) (m := m) (pp := pp) (pb := pb)
      (inp := inp) (V := V) (e := e) (k0 := k0) (p1 := p1)
      h0 hmP hW hE hCur hEnd hpb he32 hmI he h4 h4lt hp1 hk0 htd
    exact ⟨l', ExS.seq (p := Gen.prog) (s := ⟨lc, m, false⟩) hskip ht⟩
  | cons d ds =>
    have hlenS : (npSuffix inp e p1).length = e - p1 :=
      take_drop_length_eq inp p1 e hp1 he
    have hlen0 : (d :: ds).length = e - p1 := by
      rw [hcs]; exact hlenS
    simp only [List.length_cons] at hlen0
    have hlt1 : p1 < e := by omega
    have hdecomp := take_drop_cons_decomp inp p1 e d ds hlt1 he
      (by simpa [npSuffix] using hcs.symm)
    have hbyte : inp[p1]? = some d := hdecomp.1
    have hrest : ds = npSuffix inp e (p1 + 1) := by
      have := hdecomp.2
      simpa [npSuffix] using this
    have h4lt1 : p1 + 1 < 4294967296 := by omega
    by_cases hsign : d = 0x2B ∨ d = 0x2D
    · -- optional exponent sign present
      have hparse : parseExp (c :: d :: ds) =
          expAfterSign (if d = 0x2B then some true else some false) ds := by
        rcases hsign with rfl | rfl
        · have := parseExp_exp_plus (c := c) (rest := ds) hc
          simpa using this
        · have := parseExp_exp_minus (c := c) (rest := ds) hc
          simpa using this
      have hcondT : EvE Gen.prog ⟨lc, m, false⟩ npExpSignCond
          (boolVal (decide (d.toNat = 43) || decide (d.toNat = 45))) :=
        np_evExpSignT (lc := lc) (m := m) (pp := pp) (pb := pb) (e := e)
          (off := p1) (V := V) (pblk := inp) (c := d)
          h0 hmP hW hEnd hpb he32 h4 h4lt he hmI hlt1 hbyte
      have hboolT : (decide (d.toNat = 43) || decide (d.toNat = 45)) = true := by
        rcases hsign with rfl | rfl <;> decide
      have hcondT' : EvE Gen.prog ⟨lc, m, false⟩ npExpSignCond (boolVal true) := by
        simpa [hboolT] using hcondT
      have hsetP := np_exsSetP (lc := lc) (m := m) (pb := pb) (pblk := inp)
        (off := p1) h4 hmI (by omega)
      let lc2 := lc.upd 4 (.ptr pb (p1 + 1))
      have hsignEx : ExS Gen.prog ⟨lc, m, false⟩
          (.ite npExpSignCond npSetP .skip) .normal ⟨lc2, m, false⟩ :=
        ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (c := npExpSignCond) (a := npSetP) (b := .skip)
          (vc := boolVal true) (bc := true) hcondT' (truthy_boolVal true) hsetP
      have h04 : lc2 0 = some (.ptr pp 0) := by simp [lc2, Locals.upd, h0]
      have h44 : lc2 4 = some (.ptr pb (p1 + 1)) := by simp [lc2]
      have h54 : lc2 5 = some (.int IntTy.i32 1) := by simp [lc2, Locals.upd, h5]
      have hrest2 : ds = npSuffix inp e (p1 + 1) := hrest
      have hp2 : p1 + 1 ≤ e := by omega
      -- reduce the remainder cases
      by_cases htd : (takeDigits ds).1 = []
      · have hparseN : parseExp (c :: d :: ds) = none := by
          rw [hparse]
          simp [expAfterSign, htd]
        rw [hparseN]
        obtain ⟨l', ht⟩ := np_exp_bad_exs (lc := lc2) (m := m) (pp := pp) (pb := pb)
          (inp := inp) (V := V) (e := e) (k0 := k0) (p1 := p1 + 1)
          h04 hmP hW hE hCur hEnd hpb he32 hmI he h44 h4lt1 hp2 hk0
          (by rw [← hrest2]; exact htd)
        exact ⟨l', ExS.seq (p := Gen.prog) (s := ⟨lc, m, false⟩) hsignEx ht⟩
      · have hparseS : parseExp (c :: d :: ds) =
            some (if d = 0x2B then some true else some false,
              some (takeDigits ds).1, (takeDigits ds).2) := by
          rw [hparse]
          simp [expAfterSign, htd]
        rw [hparseS]
        have hloop := np_exp_loop_exs (lc := lc2) (m := m) (pp := pp) (pb := pb)
          (inp := inp) (V := V) (e := e) (k0 := k0) (p1 := p1 + 1)
          h04 hmP hW hE hCur hEnd hpb he32 hmI he h44 h4lt1 hp2
          (by rw [← hrest2]; exact htd)
        have hpEq : e - (takeDigits ds).2.length = p1 + 1 + (takeDigits ds).1.length := by
          have hlen : (npSuffix inp e (p1 + 1)).length = e - (p1 + 1) :=
            take_drop_length_eq inp (p1 + 1) e hp2 he
          rw [← hrest2] at hlen
          have htds := takeDigits_append ds
          have hl2 := congrArg List.length htds
          simp only [List.length_append] at hl2
          omega
        have hloop' : ExS Gen.prog ⟨lc2, m, false⟩
            (.seq (.ite npBadDigitCond npErrStmt .skip) (.loop npLoopBody .skip)) .normal
            ⟨lc.upd 4 (.ptr pb (e - (takeDigits ds).2.length)), m, false⟩ := by
          have h := hloop
          rw [← hrest2] at h
          simpa [lc2, hpEq, Locals.upd_upd] using h
        exact ExS.seq (p := Gen.prog) (s := ⟨lc, m, false⟩) hsignEx hloop'
    · -- no exponent sign
      have hdne1 : d ≠ 0x2B := fun h => hsign (Or.inl h)
      have hdne2 : d ≠ 0x2D := fun h => hsign (Or.inr h)
      have hparse : parseExp (c :: d :: ds) = expAfterSign none (d :: ds) :=
        parseExp_exp_other (c := c) (c1 := d) (rest := ds) hc hdne1 hdne2
      have hcond := np_evExpSignT (lc := lc) (m := m) (pp := pp) (pb := pb) (e := e)
        (off := p1) (V := V) (pblk := inp) (c := d)
        h0 hmP hW hEnd hpb he32 h4 h4lt he hmI hlt1 hbyte
      have hboolF : (decide (d.toNat = 43) || decide (d.toNat = 45)) = false := by
        have h1 : d ≠ 0x2B := hdne1
        have h2 : d ≠ 0x2D := hdne2
        have hn1 : d.toNat ≠ 43 := by
          intro h; apply h1; apply UInt8.toNat_inj.mp; rw [h]; rfl
        have hn2 : d.toNat ≠ 45 := by
          intro h; apply h2; apply UInt8.toNat_inj.mp; rw [h]; rfl
        simp [hn1, hn2]
      have hcondF : EvE Gen.prog ⟨lc, m, false⟩ npExpSignCond (boolVal false) := by
        simpa [hboolF] using hcond
      have hsignSkip : ExS Gen.prog ⟨lc, m, false⟩
          (.ite npExpSignCond npSetP .skip) .normal ⟨lc, m, false⟩ :=
        ExS.ite (p := Gen.prog) (s := ⟨lc, m, false⟩)
          (c := npExpSignCond) (a := npSetP) (b := .skip)
          (vc := boolVal false) (bc := false) hcondF (truthy_boolVal false)
          (ExS.skip (p := Gen.prog) (s := ⟨lc, m, false⟩))
      have hsuffix1 : (d :: ds) = npSuffix inp e p1 := hcs
      by_cases htd : (takeDigits (d :: ds)).1 = []
      · have hparseN : parseExp (c :: d :: ds) = none := by
          rw [hparse]
          simp [expAfterSign, htd]
        rw [hparseN]
        obtain ⟨l', ht⟩ := np_exp_bad_exs (lc := lc) (m := m) (pp := pp) (pb := pb)
          (inp := inp) (V := V) (e := e) (k0 := k0) (p1 := p1)
          h0 hmP hW hE hCur hEnd hpb he32 hmI he h4 h4lt hp1 hk0
          (by simpa [hsuffix1] using htd)
        exact ⟨l', ExS.seq (p := Gen.prog) (s := ⟨lc, m, false⟩) hsignSkip ht⟩
      · have hparseS : parseExp (c :: d :: ds) =
            some (none, some (takeDigits (d :: ds)).1, (takeDigits (d :: ds)).2) := by
          rw [hparse]
          simp [expAfterSign, htd]
        rw [hparseS]
        have hloop := np_exp_loop_exs (lc := lc) (m := m) (pp := pp) (pb := pb)
          (inp := inp) (V := V) (e := e) (k0 := k0) (p1 := p1)
          h0 hmP hW hE hCur hEnd hpb he32 hmI he h4 h4lt hp1
          (by rw [← hsuffix1]; exact htd)
        have hpEq : e - (takeDigits (d :: ds)).2.length =
            p1 + (takeDigits (d :: ds)).1.length := by
          have hlen : (npSuffix inp e p1).length = e - p1 :=
            take_drop_length_eq inp p1 e hp1 he
          rw [← hsuffix1] at hlen
          have htds := takeDigits_append (d :: ds)
          have hl2 := congrArg List.length htds
          simp only [List.length_append] at hl2
          omega
        have hloop' : ExS Gen.prog ⟨lc, m, false⟩
            (.seq (.ite npBadDigitCond npErrStmt .skip) (.loop npLoopBody .skip)) .normal
            ⟨lc.upd 4 (.ptr pb (e - (takeDigits (d :: ds)).2.length)), m, false⟩ := by
          have h := hloop
          rw [← hsuffix1] at h
          simpa [hpEq] using h
        exact ExS.seq (p := Gen.prog) (s := ⟨lc, m, false⟩) hsignSkip hloop'

private theorem parseExp_exp_some_ed {c : UInt8} {rest : Bytes} {sgn : Option Bool}
    {ed : Option Bytes} {r : Bytes} (hc : c = 0x65 ∨ c = 0x45)
    (h : parseExp (c :: rest) = some (sgn, ed, r)) : ed.isSome = true := by
  cases rest with
  | nil =>
    have hce : c = 0x65 ∨ c = 0x45 := hc
    simp_all [parseExp, expAfterSign, takeDigits]
  | cons d ds =>
    by_cases hd1 : d = 0x2B
    · subst hd1
      rw [parseExp_exp_plus hc] at h
      unfold expAfterSign at h
      by_cases htd : (takeDigits ds).1 = []
      · simp [htd] at h
      · simp [htd] at h
        obtain ⟨-, hed, -⟩ := h
        subst hed
        rfl
    · by_cases hd2 : d = 0x2D
      · subst hd2
        rw [parseExp_exp_minus hc] at h
        unfold expAfterSign at h
        by_cases htd : (takeDigits ds).1 = []
        · simp [htd] at h
        · simp [htd] at h
          obtain ⟨-, hed, -⟩ := h
          subst hed
          rfl
      · rw [parseExp_exp_other hc hd1 hd2] at h
        unfold expAfterSign at h
        by_cases htd : (takeDigits (d :: ds)).1 = []
        · simp [htd] at h
        · simp [htd] at h
          obtain ⟨-, hed, -⟩ := h
          subst hed
          rfl

/-! ## Scanning stages -/

/-- Everything the scanner reads, except the moving `p` and `is_real`. -/
private structure NpC (lc : Locals) (m : Mem) (pp pb : Nat) (inp : Bytes) (V : PV)
    (e k0 : Nat) : Prop where
  h0 : lc 0 = some (.ptr pp 0)
  hmP : m pp = some V.enc
  hW : V.WF
  hE : ErrOK pb V
  hCur : CurAt V pb k0
  hEnd : EndAt V pb e
  hpb : pb < 4294967295
  he32 : e < 4294967296
  hmI : m pb = some inp
  he : e ≤ inp.length
  hk0 : k0 < 4294967296

private theorem NpC.mono {lc lc' : Locals} {m pp pb inp V e k0}
    (h : NpC lc m pp pb inp V e k0) (h' : lc' 0 = lc 0) : NpC lc' m pp pb inp V e k0 :=
  { h with h0 := h'.trans h.h0 }

/-- Locals agree except for `p` and `is_real`. -/
private def NpL (lc lc' : Locals) : Prop := ∀ i, i ≠ 4 → i ≠ 5 → lc' i = lc i

private theorem npSuffix_length {inp : Bytes} {e q : Nat} (hq : q ≤ e) (he : e ≤ inp.length) :
    (npSuffix inp e q).length = e - q := take_drop_length_eq inp q e hq he

private theorem npSuffix_cons {inp : Bytes} {e q : Nat} {c : UInt8} {cs : Bytes}
    (hq : q ≤ e) (he : e ≤ inp.length) (h : npSuffix inp e q = c :: cs) :
    q < e ∧ inp[q]? = some c ∧ cs = npSuffix inp e (q + 1) := by
  have hl := npSuffix_length hq he
  rw [h] at hl; simp only [List.length_cons] at hl
  have hlt : q < e := by omega
  have hd := take_drop_cons_decomp inp q e c cs hlt he h
  exact ⟨hlt, hd.1, hd.2⟩

private theorem npSuffix_nil {inp : Bytes} {e q : Nat}
    (hq : q ≤ e) (he : e ≤ inp.length) (h : npSuffix inp e q = []) : q = e := by
  have hl := npSuffix_length hq he
  rw [h] at hl; simp only [List.length_nil] at hl; omega

private theorem npDigits_pos {inp : Bytes} {e q : Nat} (hq : q ≤ e) (he : e ≤ inp.length) :
    q + (takeDigits (npSuffix inp e q)).1.length ≤ e ∧
    npSuffix inp e (q + (takeDigits (npSuffix inp e q)).1.length) =
      (takeDigits (npSuffix inp e q)).2 := by
  have h1 := npSuffix_length hq he
  have h2 := congrArg List.length (takeDigits_append (npSuffix inp e q))
  simp only [List.length_append] at h2
  exact ⟨by omega, take_drop_after_takeDigits inp q e hq he⟩

private theorem u8_ne_toNat {c : UInt8} {k : UInt8} (h : c ≠ k) : c.toNat ≠ k.toNat :=
  fun e => h (UInt8.toNat_inj.mp e)

private theorem npSetReal_exs {lc : Locals} {m : Mem} :
    ExS Gen.prog ⟨lc, m, false⟩ npSetReal .normal ⟨lc.upd 5 (.int IntTy.i32 1), m, false⟩ :=
  ExS.set (EvE.const _)

private theorem np_exp_stage {lc : Locals} {m : Mem} {pp pb : Nat} {inp : Bytes} {V : PV}
    {e k0 q r : Nat} (C : NpC lc m pp pb inp V e k0) (hq : q ≤ e)
    (h4 : lc 4 = some (.ptr pb q)) (h5 : lc 5 = some (.int IntTy.i32 r)) :
    match parseExp (npSuffix inp e q) with
    | none => ∃ lc', ExS Gen.prog ⟨lc, m, false⟩ npExpIte (.ret (some (.int IntTy.i32 0)))
        ⟨lc', m.upd pp (npErrV V pb k0).enc, false⟩
    | some (_, ed, rest) => ∃ lc', ExS Gen.prog ⟨lc, m, false⟩ npExpIte .normal ⟨lc', m, false⟩ ∧
        NpL lc lc' ∧ lc' 4 = some (.ptr pb (e - rest.length)) ∧
        lc' 5 = some (.int IntTy.i32 (if ed.isSome then 1 else r)) := by
  have hq32 : q < 4294967296 := by have := C.he32; omega
  cases hS : npSuffix inp e q with
  | nil =>
    have := npSuffix_nil hq C.he hS
    subst this
    exact ⟨lc, ExS.ite (bc := false) (np_evExpCondF C.h0 C.hmP C.hW C.hEnd C.hpb C.he32 h4 hq32
      (Nat.le_refl _)) (truthy_boolVal false) ExS.skip, fun _ _ _ => rfl, by simpa using h4,
      by simpa using h5⟩
  | cons c cs =>
    obtain ⟨hlt, hbyte, hcs⟩ := npSuffix_cons hq C.he hS
    have hcond := np_evExpCondT C.h0 C.hmP C.hW C.hEnd C.hpb C.he32 h4 hq32 C.he C.hmI hlt hbyte
    by_cases hc : c = 0x65 ∨ c = 0x45
    · have hb : (decide (c.toNat = 101) || decide (c.toNat = 69)) = true := by
        rcases hc with rfl | rfl <;> decide
      rw [hb] at hcond
      let l1 := lc.upd 5 (.int IntTy.i32 1)
      let l2 := l1.upd 4 (.ptr pb (q + 1))
      have a4 : l1 4 = some (.ptr pb q) := by simp [l1, Locals.upd, h4]
      have x2 : ExS Gen.prog ⟨l1, m, false⟩ npSetP .normal ⟨l2, m, false⟩ :=
        np_exsSetP a4 C.hmI (by have := C.he; omega)
      have ht := np_exp_sign_tail_exs (lc := l2) (m := m) (pp := pp) (pb := pb) (inp := inp) (V := V)
        (e := e) (k0 := k0) (p1 := q + 1) (cs := cs) (c := c) hc (by simp [l2, l1, Locals.upd, C.h0])
        C.hmP C.hW C.hE C.hCur C.hEnd C.hpb C.he32 C.hk0 C.hmI C.he (by simp [l2, Locals.upd])
        (by have := C.he32; omega) hlt (by simp [l2, l1, Locals.upd]) hcs
      cases hp : parseExp (c :: cs) with
      | none =>
        rw [hp] at ht
        obtain ⟨l', hx⟩ := ht
        exact ⟨l', ExS.ite (bc := true) hcond (truthy_boolVal true)
          (ExS.seq npSetReal_exs (ExS.seq x2 hx))⟩
      | some t =>
        obtain ⟨sgn, ed, rest⟩ := t
        rw [hp] at ht
        have hed := parseExp_exp_some_ed hc hp
        refine ⟨_, ExS.ite (bc := true) hcond (truthy_boolVal true)
          (ExS.seq npSetReal_exs (ExS.seq x2 ht)), ?_, by simp [Locals.upd], ?_⟩
        · intro i h1 h2; simp [l2, l1, Locals.upd, h1, h2]
        · simp [l2, l1, Locals.upd, hed]
    · have h1 : c ≠ 0x65 := fun h => hc (Or.inl h)
      have h2 : c ≠ 0x45 := fun h => hc (Or.inr h)
      have hb : (decide (c.toNat = 101) || decide (c.toNat = 69)) = false := by
        have n1 : c.toNat ≠ 101 := u8_ne_toNat h1
        have n2 : c.toNat ≠ 69 := u8_ne_toNat h2
        simp [n1, n2]
      rw [hb] at hcond
      rw [parseExp_nonexp h1 h2]
      have hl := npSuffix_length hq C.he
      rw [hS] at hl
      refine ⟨lc, ExS.ite (bc := false) hcond (truthy_boolVal false) ExS.skip,
        fun _ _ _ => rfl, ?_, by simpa using h5⟩
      rw [hl, h4]; congr 2; omega

private theorem np_frac_exp_stage {lc : Locals} {m : Mem} {pp pb : Nat} {inp : Bytes} {V : PV}
    {e k0 q : Nat} (C : NpC lc m pp pb inp V e k0) (hq : q ≤ e)
    (h4 : lc 4 = some (.ptr pb q)) (h5 : lc 5 = some (.int IntTy.i32 0)) (R : Stmt) :
    match parseFracExp (npSuffix inp e q) with
    | none => ∃ lc', ExS Gen.prog ⟨lc, m, false⟩ (.seq npFracIte (.seq npExpIte R))
        (.ret (some (.int IntTy.i32 0))) ⟨lc', m.upd pp (npErrV V pb k0).enc, false⟩
    | some (fr, _, ed, rest) => ∃ lc',
        (∀ o s, ExS Gen.prog ⟨lc', m, false⟩ R o s →
          ExS Gen.prog ⟨lc, m, false⟩ (.seq npFracIte (.seq npExpIte R)) o s) ∧
        NpL lc lc' ∧ lc' 4 = some (.ptr pb (e - rest.length)) ∧
        lc' 5 = some (.int IntTy.i32 (if fr.isNone && ed.isNone then 0 else 1)) := by
  have hq32 : q < 4294967296 := by have := C.he32; omega
  -- no fraction: only the exponent stage runs
  have nofrac : ExS Gen.prog ⟨lc, m, false⟩ npFracIte .normal ⟨lc, m, false⟩ →
      parseFracExp (npSuffix inp e q) = (match parseExp (npSuffix inp e q) with
        | none => none | some (sgn, ed, r) => some (none, sgn, ed, r)) →
      match parseFracExp (npSuffix inp e q) with
      | none => ∃ lc', ExS Gen.prog ⟨lc, m, false⟩ (.seq npFracIte (.seq npExpIte R))
          (.ret (some (.int IntTy.i32 0))) ⟨lc', m.upd pp (npErrV V pb k0).enc, false⟩
      | some (fr, _, ed, rest) => ∃ lc',
          (∀ o s, ExS Gen.prog ⟨lc', m, false⟩ R o s →
            ExS Gen.prog ⟨lc, m, false⟩ (.seq npFracIte (.seq npExpIte R)) o s) ∧
          NpL lc lc' ∧ lc' 4 = some (.ptr pb (e - rest.length)) ∧
          lc' 5 = some (.int IntTy.i32 (if fr.isNone && ed.isNone then 0 else 1)) := by
    intro hx hpe
    have hs := np_exp_stage C hq h4 h5
    rw [hpe]
    cases hp : parseExp (npSuffix inp e q) with
    | none =>
      rw [hp] at hs; obtain ⟨l', h⟩ := hs
      exact ⟨l', ExS.seq hx (ExS.seq_ret h)⟩
    | some t =>
      obtain ⟨sgn, ed, rest⟩ := t
      rw [hp] at hs; obtain ⟨l', h, hL, g4, g5⟩ := hs
      refine ⟨l', fun o s hR => ExS.seq hx (ExS.seq h hR), hL, g4, ?_⟩
      rw [g5]; cases ed <;> rfl
  cases hS : npSuffix inp e q with
  | nil =>
    have := npSuffix_nil hq C.he hS
    rw [← hS]
    refine nofrac (ExS.ite (bc := false) (np_evDotF C.h0 C.hmP C.hW C.hEnd C.hpb C.he32 h4 hq32
      (by omega)) (truthy_boolVal false) ExS.skip) ?_
    rw [hS]; rfl
  | cons c cs =>
    obtain ⟨hlt, hbyte, hcs⟩ := npSuffix_cons hq C.he hS
    have hcond := np_evDotT C.h0 C.hmP C.hW C.hEnd C.hpb C.he32 h4 hq32 C.he C.hmI hlt hbyte
    by_cases hc : c = 0x2E
    · subst hc
      have hcond' : EvE Gen.prog ⟨lc, m, false⟩ npDotCond (boolVal true) := by simpa using hcond
      let l1 := lc.upd 5 (.int IntTy.i32 1)
      let l2 := l1.upd 4 (.ptr pb (q + 1))
      have a4 : l1 4 = some (.ptr pb q) := by simp [l1, Locals.upd, h4]
      have x2 : ExS Gen.prog ⟨l1, m, false⟩ npSetP .normal ⟨l2, m, false⟩ :=
        np_exsSetP a4 C.hmI (by have := C.he; omega)
      have C2 : NpC l2 m pp pb inp V e k0 := C.mono (by simp [l2, l1, Locals.upd])
      have b4 : l2 4 = some (.ptr pb (q + 1)) := by simp [l2, Locals.upd]
      have hq1 : q + 1 < 4294967296 := by have := C.he32; omega
      change match fracAfter cs with | none => _ | some (fr, _, ed, rest) => _
      by_cases htd : (takeDigits cs).1 = []
      · rw [fracAfter_digits_nil htd]
        obtain ⟨l', hx⟩ := np_exp_bad_exs C2.h0 C2.hmP C2.hW C2.hE C2.hCur C2.hEnd C2.hpb C2.he32
          C2.hmI C2.he b4 hq1 hlt C2.hk0 (by rw [← hcs]; exact htd)
        exact ⟨l', ExS.seq_ret (ExS.ite (bc := true) hcond' (truthy_boolVal true)
          (ExS.seq npSetReal_exs (ExS.seq x2 hx)))⟩
      · have hx := np_exp_loop_exs C2.h0 C2.hmP C2.hW C2.hE C2.hCur C2.hEnd C2.hpb C2.he32
          C2.hmI C2.he b4 hq1 hlt (by rw [← hcs]; exact htd)
        obtain ⟨hle, hsuf⟩ := npDigits_pos (inp := inp) (e := e) (q := q + 1) hlt C.he
        rw [← hcs] at hle hsuf hx
        let l3 := l2.upd 4 (.ptr pb (q + 1 + (takeDigits cs).1.length))
        have hfr : ExS Gen.prog ⟨lc, m, false⟩ npFracIte .normal ⟨l3, m, false⟩ :=
          ExS.ite (bc := true) hcond' (truthy_boolVal true)
            (ExS.seq npSetReal_exs (ExS.seq x2 hx))
        have hs := np_exp_stage (lc := l3) (r := 1) (C2.mono (by simp [l3, Locals.upd])) hle
          (by simp [l3, Locals.upd]) (by simp [l3, l2, l1, Locals.upd])
        rw [hsuf] at hs
        cases hp : parseExp (takeDigits cs).2 with
        | none =>
          rw [hp] at hs; obtain ⟨l', h⟩ := hs
          rw [fracAfter_digits_none htd hp]
          exact ⟨l', ExS.seq hfr (ExS.seq_ret h)⟩
        | some t =>
          obtain ⟨sgn, ed, rest⟩ := t
          rw [hp] at hs; obtain ⟨l', h, hL, g4, g5⟩ := hs
          rw [fracAfter_digits_some htd hp]
          refine ⟨l', fun o s hR => ExS.seq hfr (ExS.seq h hR), ?_, g4, ?_⟩
          · intro i h1 h2; rw [hL i h1 h2]; simp [l3, l2, l1, Locals.upd, h1, h2]
          · rw [g5]; simp
    · have n1 : c.toNat ≠ 46 := u8_ne_toNat hc
      rw [← hS]
      refine nofrac (ExS.ite (bc := false) (gcond' hcond n1) (truthy_boolVal false) ExS.skip) ?_
      rw [hS, parseFracExp_nondot hc]
      cases parseExp (c :: cs) <;> rfl

/-- Integer part, fraction and exponent, starting right after the sign. -/
private theorem np_num_stage {lc : Locals} {m : Mem} {pp pb : Nat} {inp : Bytes} {V : PV}
    {e k0 q : Nat} (C : NpC lc m pp pb inp V e k0) (hq : q ≤ e)
    (h4 : lc 4 = some (.ptr pb q)) (h5 : lc 5 = some (.int IntTy.i32 0)) (neg : Bool) (R : Stmt) :
    match numAfter neg (npSuffix inp e q) with
    | none => ∃ lc', ExS Gen.prog ⟨lc, m, false⟩
        (.seq (.ite npGeEnd npErrStmt .skip) (.seq npIntIte (.seq npFracIte (.seq npExpIte R))))
        (.ret (some (.int IntTy.i32 0))) ⟨lc', m.upd pp (npErrV V pb k0).enc, false⟩
    | some (n, rest) => ∃ lc',
        (∀ o s, ExS Gen.prog ⟨lc', m, false⟩ R o s →
          ExS Gen.prog ⟨lc, m, false⟩ (.seq (.ite npGeEnd npErrStmt .skip)
            (.seq npIntIte (.seq npFracIte (.seq npExpIte R)))) o s) ∧
        NpL lc lc' ∧ lc' 4 = some (.ptr pb (e - rest.length)) ∧
        lc' 5 = some (.int IntTy.i32 (if n.isIntLexeme then 0 else 1)) := by
  have hq32 : q < 4294967296 := by have := C.he32; omega
  have hge := np_evPtrGe4 C.h0 C.hmP C.hW C.hEnd C.hpb C.he32 h4
  have herr := np_error_exs C.h0 C.hmP C.hW C.hE C.hCur C.hpb C.hk0
  cases hS : npSuffix inp e q with
  | nil =>
    have := npSuffix_nil hq C.he hS
    exact ⟨lc, ExS.seq_ret (ExS.ite (bc := true) (gcond hge (by omega)) (truthy_boolVal true) herr)⟩
  | cons c cs =>
    obtain ⟨hlt, hbyte, hcs⟩ := npSuffix_cons hq C.he hS
    have hqi : q < inp.length := by have := C.he; omega
    have hg : ExS Gen.prog ⟨lc, m, false⟩ (.ite npGeEnd npErrStmt .skip) .normal ⟨lc, m, false⟩ :=
      ExS.ite (bc := false) (gcond' hge (by omega)) (truthy_boolVal false) ExS.skip
    have hz := np_evZeroT h4 C.hmI hqi hbyte
    let l1 := lc.upd 4 (.ptr pb (q + 1))
    have x1 : ExS Gen.prog ⟨lc, m, false⟩ npSetP .normal ⟨l1, m, false⟩ :=
      np_exsSetP h4 C.hmI hqi
    have C1 : NpC l1 m pp pb inp V e k0 := C.mono (by simp [l1, Locals.upd])
    have a4 : l1 4 = some (.ptr pb (q + 1)) := by simp [l1, Locals.upd]
    have a5 : l1 5 = some (.int IntTy.i32 0) := by simp [l1, Locals.upd, h5]
    simp only [numAfter]
    by_cases hc : c = 0x30
    · subst hc
      have hint : ExS Gen.prog ⟨lc, m, false⟩ npIntIte .normal ⟨l1, m, false⟩ :=
        ExS.ite (bc := true) (gcond hz (by decide)) (truthy_boolVal true) x1
      have hs := np_frac_exp_stage C1 hlt a4 a5 R
      rw [← hcs] at hs
      simp only [if_true]
      cases hp : parseFracExp cs with
      | none =>
        rw [hp] at hs; obtain ⟨l', h⟩ := hs
        exact ⟨l', ExS.seq hg (ExS.seq hint h)⟩
      | some t =>
        obtain ⟨fr, sgn, ed, rest⟩ := t
        rw [hp] at hs; obtain ⟨l', h, hL, g4, g5⟩ := hs
        refine ⟨l', fun o s hR => ExS.seq hg (ExS.seq hint (h o s hR)), ?_, g4, g5⟩
        intro i h1 h2; rw [hL i h1 h2]; simp [l1, Locals.upd, h1]
    · have n0 : c.toNat ≠ 48 := u8_ne_toNat hc
      have hfd := np_evFirstDigitCond h4 C.hmI hqi hbyte
      simp only [if_neg hc]
      by_cases hd : isDigit c = true
      · have hr : 49 ≤ c.toNat ∧ c.toNat ≤ 57 := by
          have : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by simpa [isDigit] using hd
          omega
        simp only [hd, if_true]
        have hx := np_loop_exs C1.h0 C1.hmP C1.hW C1.hEnd C1.hpb C1.he32 a4
          (by have := C.he32; omega) C1.hmI C1.he hlt
        dsimp only at hx
        obtain ⟨hle, hsuf⟩ := npDigits_pos (inp := inp) (e := e) (q := q + 1) hlt C.he
        change ExS Gen.prog _ _ _ ⟨l1.upd 4 (.ptr pb (q + 1 +
          (takeDigits (npSuffix inp e (q + 1))).1.length)), m, false⟩ at hx
        rw [← hcs] at hle hsuf hx
        let l2 := l1.upd 4 (.ptr pb (q + 1 + (takeDigits cs).1.length))
        have hint : ExS Gen.prog ⟨lc, m, false⟩ npIntIte .normal ⟨l2, m, false⟩ :=
          ExS.ite (bc := false) (gcond' hz n0) (truthy_boolVal false)
            (ExS.ite (bc := true) (gcond hfd hr) (truthy_boolVal true) (ExS.seq x1 hx))
        have hs := np_frac_exp_stage (lc := l2) (C1.mono (by simp [l2, Locals.upd])) hle
          (by simp [l2, Locals.upd]) (by simp [l2, Locals.upd, a5]) R
        rw [hsuf] at hs
        cases hp : parseFracExp (takeDigits cs).2 with
        | none =>
          rw [hp] at hs; obtain ⟨l', h⟩ := hs
          exact ⟨l', ExS.seq hg (ExS.seq hint h)⟩
        | some t =>
          obtain ⟨fr, sgn, ed, rest⟩ := t
          rw [hp] at hs; obtain ⟨l', h, hL, g4, g5⟩ := hs
          refine ⟨l', fun o s hR => ExS.seq hg (ExS.seq hint (h o s hR)), ?_, g4, g5⟩
          intro i h1 h2; rw [hL i h1 h2]; simp [l2, l1, Locals.upd, h1]
      · have hr : ¬ (49 ≤ c.toNat ∧ c.toNat ≤ 57) := by
          intro h; apply hd; simp [isDigit]; omega
        have hd' : isDigit c = false := by simpa using hd
        simp only [hd', Bool.false_eq_true, if_false]
        exact ⟨lc, ExS.seq hg (ExS.seq_ret (ExS.ite (bc := false) (gcond' hz n0)
          (truthy_boolVal false) (ExS.ite (bc := false) (gcond' hfd hr) (truthy_boolVal false) herr)))⟩

/-- The whole scan. -/
private theorem np_scan {lc : Locals} {m : Mem} {pp pb : Nat} {inp : Bytes} {V : PV}
    {e k0 : Nat} (C : NpC lc m pp pb inp V e k0) (hk : k0 ≤ e) :
    match parseNumber (npSuffix inp e k0) with
    | none => ∃ lc', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_number.body
        (.ret (some (.int IntTy.i32 0))) ⟨lc', m.upd pp (npErrV V pb k0).enc, false⟩
    | some (n, rest) => ∃ lc',
        (∀ o s, ExS Gen.prog ⟨lc', m, false⟩ (.seq npIntBranch npRealBranch) o s →
          ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_number.body o s) ∧
        lc' 0 = lc 0 ∧ lc' 1 = lc 1 ∧ lc' 2 = lc 2 ∧ lc' 3 = some (.ptr pb k0) ∧
        lc' 4 = some (.ptr pb (e - rest.length)) ∧
        lc' 5 = some (.int IntTy.i32 (if n.isIntLexeme then 0 else 1)) := by
  let l1 := lc.upd 3 (.ptr pb k0)
  let l2 := l1.upd 4 (.ptr pb k0)
  let l3 := l2.upd 5 (.int IntTy.i32 0)
  have x1 : ExS Gen.prog ⟨lc, m, false⟩ (.set 3 npCurLoad) .normal ⟨l1, m, false⟩ :=
    ExS.set (np_evParserCur C.h0 C.hmP C.hW C.hCur C.hpb C.hk0)
  have x2 : ExS Gen.prog ⟨l1, m, false⟩ (.set 4 npCurLoad) .normal ⟨l2, m, false⟩ :=
    ExS.set (np_evParserCur (by simp [l1, Locals.upd, C.h0]) C.hmP C.hW C.hCur C.hpb C.hk0)
  have x3 : ExS Gen.prog ⟨l2, m, false⟩ (.set 5 (npC32 0)) .normal ⟨l3, m, false⟩ :=
    ExS.set (EvE.const _)
  have C3 : NpC l3 m pp pb inp V e k0 := C.mono (by simp [l3, l2, l1, Locals.upd])
  have a4 : l3 4 = some (.ptr pb k0) := by simp [l3, l2, Locals.upd]
  have a5 : l3 5 = some (.int IntTy.i32 0) := by simp [l3, Locals.upd]
  have pre : ∀ {o s}, ExS Gen.prog ⟨l3, m, false⟩ (.seq (.ite npMinusCond npSetP .skip)
      (.seq (.ite npGeEnd npErrStmt .skip) (.seq npIntIte (.seq npFracIte (.seq npExpIte
        (.seq npIntBranch npRealBranch)))))) o s →
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_number.body o s := fun h => by
    rw [np_body_eq]; exact ExS.seq x1 (ExS.seq x2 (ExS.seq x3 h))
  -- finish from the state after the optional sign
  have fin : ∀ (l4 : Locals) (q : Nat) (neg : Bool),
      ExS Gen.prog ⟨l3, m, false⟩ (.ite npMinusCond npSetP .skip) .normal ⟨l4, m, false⟩ →
      NpL l3 l4 → q ≤ e → l4 4 = some (.ptr pb q) → l4 5 = some (.int IntTy.i32 0) →
      parseNumber (npSuffix inp e k0) = numAfter neg (npSuffix inp e q) →
      match parseNumber (npSuffix inp e k0) with
      | none => ∃ lc', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_number.body
          (.ret (some (.int IntTy.i32 0))) ⟨lc', m.upd pp (npErrV V pb k0).enc, false⟩
      | some (n, rest) => ∃ lc',
          (∀ o s, ExS Gen.prog ⟨lc', m, false⟩ (.seq npIntBranch npRealBranch) o s →
            ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_number.body o s) ∧
          lc' 0 = lc 0 ∧ lc' 1 = lc 1 ∧ lc' 2 = lc 2 ∧ lc' 3 = some (.ptr pb k0) ∧
          lc' 4 = some (.ptr pb (e - rest.length)) ∧
          lc' 5 = some (.int IntTy.i32 (if n.isIntLexeme then 0 else 1)) := by
    intro l4 q neg hx hL hq h4 h5 hpe
    have hs := np_num_stage (C3.mono (hL 0 (by decide) (by decide))) hq h4 h5 neg
      (.seq npIntBranch npRealBranch)
    rw [hpe]
    cases hp : numAfter neg (npSuffix inp e q) with
    | none =>
      rw [hp] at hs; obtain ⟨l', h⟩ := hs
      exact ⟨l', pre (ExS.seq hx h)⟩
    | some t =>
      obtain ⟨n, rest⟩ := t
      rw [hp] at hs; obtain ⟨l', h, hL', g4, g5⟩ := hs
      have g : ∀ i, i ≠ 4 → i ≠ 5 → l' i = l3 i := fun i h1 h2 => (hL' i h1 h2).trans (hL i h1 h2)
      refine ⟨l', fun o s hR => pre (ExS.seq hx (h o s hR)), ?_, ?_, ?_, ?_, g4, g5⟩ <;>
        rw [g _ (by decide) (by decide)] <;> simp [l3, l2, l1, Locals.upd]
  cases hS : npSuffix inp e k0 with
  | nil =>
    have := npSuffix_nil hk C.he hS
    rw [← hS]
    refine fin l3 k0 false (ExS.ite (bc := false) (np_evMinusF C3.h0 C3.hmP C3.hW C3.hEnd C3.hpb
      C3.he32 a4 C.hk0 (by omega)) (truthy_boolVal false) ExS.skip) (fun _ _ _ => rfl) hk a4 a5 ?_
    exact parseNumber_nonminus (by rw [hS]; simp)
  | cons c cs =>
    obtain ⟨hlt, hbyte, hcs⟩ := npSuffix_cons hk C.he hS
    have hcond := np_evMinusT C3.h0 C3.hmP C3.hW C3.hEnd C3.hpb C3.he32 a4 C.hk0 C.he C.hmI hlt hbyte
    by_cases hc : c = 0x2D
    · subst hc
      rw [← hS]
      refine fin (l3.upd 4 (.ptr pb (k0 + 1))) (k0 + 1) true
        (ExS.ite (bc := true) (gcond hcond (by decide)) (truthy_boolVal true)
          (np_exsSetP a4 C.hmI (by have := C.he; omega)))
        (fun i h1 _ => by simp [Locals.upd, h1]) hlt (by simp [Locals.upd])
        (by simp [Locals.upd, a5]) ?_
      rw [hS, parseNumber_minus, hcs]
    · rw [← hS]
      refine fin l3 k0 false (ExS.ite (bc := false) (gcond' hcond (u8_ne_toNat hc))
        (truthy_boolVal false) ExS.skip) (fun _ _ _ => rfl) hk a4 a5 ?_
      exact parseNumber_nonminus (by rw [hS]; simpa using hc)

/-! ## Result stores and frames -/

private theorem np_finish {lc : Locals} {m : Mem} {pp ob oo pb q k : Nat} {V : PV} {blk : Block}
    (h0 : lc 0 = some (.ptr pp 0)) (h1 : lc 1 = some (.ptr ob oo)) (h4 : lc 4 = some (.ptr pb q))
    (hmP : m pp = some V.enc) (hmO : m ob = some blk) (hoo : oo + 24 ≤ blk.length)
    (hne : pp ≠ ob) (hk : k < 256) :
    ExS Gen.prog ⟨lc, m, false⟩ (.seq (npStoreType k) (.seq npStoreCur (npRet 1)))
      (.ret (some (.int IntTy.i32 1)))
      ⟨lc, (m.upd ob (splice blk oo (encodeLE 4 k))).upd pp
        { V with cur := ptrPack (.ptr pb q) }.enc, false⟩ := by
  have x1 : ExS Gen.prog ⟨lc, m, false⟩ (npStoreType k) .normal
      ⟨lc, m.upd ob (splice blk oo (encodeLE 4 k)), false⟩ := by
    have ha := evFieldShift (off := 0) (evVarL (m := m) (rr := false) h1) hmO (by omega)
    refine exsStoreU32At ha (EvE.cast (EvE.const _) ?_) rfl hmO (by omega)
    exact evalCast_u32_i32_small k hk
  have hmP' : (m.upd ob (splice blk oo (encodeLE 4 k))) pp = some V.enc := by
    simp [Mem.upd, hne, hmP]
  have x2 := exsStorePtrAt (evFieldShift (off := 0) (evVarL (rr := false) h0) hmP' (by simp))
    (evVarL h4) rfl hmP' (by simp)
  rw [PV.splice_cur] at x2
  exact ExS.seq x1 (ExS.seq x2 (ExS.ret (EvE.const _)))

private theorem np_mem_eq {m m1 : Mem} {sp ob : Nat} {sblk oblk : Block}
    (hs : m1 sp = some sblk) (ho : m1 ob = some oblk)
    (hk : ∀ b, b ≠ sp → b ≠ ob → m1 b = m b) : m1 = (m.upd sp sblk).upd ob oblk := by
  funext x
  by_cases h1 : x = ob
  · subst h1; simp [Mem.upd, ho]
  · by_cases h2 : x = sp
    · subst h2; simp [Mem.upd, h1, hs]
    · simp [Mem.upd, h1, h2, hk x h2 h1]

private theorem PV.WF_cur {V : PV} (h : V.WF) {v : Nat} (hv : v < 18446744073709551616) :
    ({ V with cur := v } : PV).WF := ⟨hv, h.2⟩

private theorem PV.WF_err {V : PV} (h : V.WF) {v : Nat} (hv : v < 18446744073709551616) :
    ({ V with err := v } : PV).WF := ⟨h.1, h.2.1, hv, h.2.2.2⟩

private theorem np_fail_frame {m m1 : Mem} {pp pb sp ob : Nat} {inp : Bytes} {V : PV}
    {k0 e oo : Nat} {f32 : Bool} (T : TreeCtx m pp pb sp ob inp V k0 e oo f32)
    {sblk : Block} (hs : m1 sp = some sblk) (hsl : sblk.length = 3064)
    (hk : ∀ b, b ≠ sp → m1 b = m b) :
    TreeFailFrame m (m1.upd pp (npErrV V pb k0).enc) pp pb sp ob inp V (npErrV V pb k0) := by
  obtain ⟨⟨hmP, hW, hmI, hppb, hpM, hbM, hpb, hil, hAI⟩, hE, hBZ, hpf, hCur, hEnd, hke, he,
    ⟨sb0, hsb0, hsbl⟩, ⟨ob0, hob0, hobl⟩, hpsp, hpbsp, hobsp, hspM, hpob, hpbob, hobM, hlit,
    l1, l2, l3, l4⟩ := T
  have hk0 : k0 < 4294967296 := by omega
  have hm1 : m1 = m.upd sp sblk := by
    funext x; by_cases h : x = sp
    · subst h; simp [Mem.upd, hs]
    · simp [Mem.upd, h, hk x h]
  have hEpk : ptrPack (.ptr pb k0) < 18446744073709551616 := ptrPack_lt2 hpb hk0
  have hverr : (npErrV V pb k0).err ≠ 0 := by
    simp only [npErrV]; split
    · exact ptrPack_ne_zero _ _
    · assumption
  subst hm1
  refine ⟨⟨by simp, ?_, by simp [Mem.upd, hppb.symm, hpbsp, hmI], hppb, hpM, hbM, hpb, hil,
    sbA_AV_upd (V := V) (sbA_AV_upd hAI (by simp [hsb0]) hspM) (by simp [Mem.upd, hpsp, hmP]) hpM⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hBZ, hverr, fun h => by simp [npErrV, h]⟩,
    by simp [Mem.upd, hppb.symm, hpbsp], by simp [Mem.upd, hpob.symm, hobsp],
    ⟨sblk, by simp [Mem.upd, hpsp.symm], hsl⟩, ?_, ?_, by simp [Mem.upd, l1, l3, hlit], ?_, k0, by omega, hCur⟩
  · exact PV.WF_err hW (by split; exact hEpk; exact hW.2.2.1)
  · intro x hx _ _
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    simp [Mem.upd, hx.1, hx.2.2.1]
  · intro x hx _ _
    have h1 : x ≠ pp := by rintro rfl; rw [hmP] at hx; cases hx
    have h2 : x ≠ sp := by rintro rfl; rw [hsb0] at hx; cases hx
    simp [Mem.upd, h1, h2, hx]
  · unfold ErrOK npErrV
    by_cases h : V.err = 0
    · right; exact ⟨k0, by simp [h], hpb, hk0⟩
    · simp only [h, if_false]; unfold ErrOK at hE; simpa [h] using hE

private theorem np_ok_frame {m m1 : Mem} {pp pb sp ob : Nat} {inp : Bytes} {V : PV}
    {k0 e oo q w k : Nat} {f32 : Bool} {v : Value} (T : TreeCtx m pp pb sp ob inp V k0 e oo f32)
    {sblk oblk : Block} (hs : m1 sp = some sblk) (hsl : sblk.length = 3064)
    (hmO : m ob = some oblk) (ho : m1 ob = some (splice oblk (oo + 8) (encodeLE 8 w)))
    (hk : ∀ b, b ≠ sp → b ≠ ob → m1 b = m b) (hq : q < 4294967296)
    (hw : w < 18446744073709551616) (hk4 : k < 4294967296)
    (hv : ∀ (m : Mem) (blk : Block), m ob = some blk → ob ≠ allocMetaBlockId →
      oo + 24 ≤ blk.length → Fld32 blk oo k → Fld blk (oo + 8) w → ValAt m ob oo v []) :
    TreeOutFrame m ((m1.upd ob (splice (splice oblk (oo + 8) (encodeLE 8 w)) oo (encodeLE 4 k))).upd pp
      { V with cur := ptrPack (.ptr pb q) }.enc) pp pb sp ob inp V
      { V with cur := ptrPack (.ptr pb q) } oo v [] := by
  obtain ⟨⟨hmP, hW, hmI, hppb, hpM, hbM, hpb, hil, hAI⟩, hE, hBZ, hpf, hCur, hEnd, hke, he,
    ⟨sb0, hsb0, hsbl⟩, ⟨ob0, hob0, hobl⟩, hpsp, hpbsp, hobsp, hspM, hpob, hpbob, hobM, hlit,
    l1, l2, l3, l4⟩ := T
  rw [hmO] at hob0; cases hob0
  have hm1 := np_mem_eq hs ho hk
  subst hm1
  rw [Mem.upd_upd]
  have hl1 : (splice oblk (oo + 8) (encodeLE 8 w)).length = oblk.length :=
    splice_length _ _ _ (by rw [encodeLE_length]; omega)
  have hl2 : (splice (splice oblk (oo + 8) (encodeLE 8 w)) oo (encodeLE 4 k)).length = oblk.length := by
    rw [splice_length _ _ _ (by rw [encodeLE_length]; omega), hl1]
  have hf1 : Fld (splice oblk (oo + 8) (encodeLE 8 w)) (oo + 8) w := Fld.splice_same (by omega) hw
  generalize hB : splice (splice oblk (oo + 8) (encodeLE 8 w)) oo (encodeLE 4 k) = B at hl2 ⊢
  have hf2 : Fld B (oo + 8) w := by
    rw [← hB]; exact hf1.splice_other (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)
  have hf3 : Fld32 B oo k := by rw [← hB]; exact Fld32.splice_same (by omega) hk4
  have hA1 := sbA_AV_upd (V' := V) (blk := sblk) hAI (by simp [hsb0]) hspM
  have hA2 := sbA_AV_upd (V' := V) (b := ob) (blk := B) hA1 (by simp [Mem.upd, hobsp, hmO]) hobM
  have hA3 := sbA_AV_upd (V' := { V with cur := ptrPack (.ptr pb q) }) (b := pp) (blk := ({ V with cur := ptrPack (.ptr pb q) } : PV).enc) hA2
    (by simp [Mem.upd, hpsp, hpob, hmP]) hpM
  refine ⟨⟨by simp, PV.WF_cur hW (ptrPack_lt2 hpb hq), by simp [Mem.upd, hppb.symm, hpbsp, hpbob, hmI],
    hppb, hpM, hbM, hpb, hil, hA3⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hBZ⟩,
    by simp [Mem.upd, hppb.symm, hpbsp, hpbob], ⟨sblk, by simp [Mem.upd, hpsp.symm, hobsp.symm], hsl⟩,
    hv _ B (by simp [Mem.upd, hpob.symm]) hobM (by omega) hf3 hf2, by intro x hx; simp at hx, ?_, ?_,
    by simp [Mem.upd, l1, l3, l4, hlit], oblk, B, hmO, by simp [Mem.upd, hpob.symm], hl2, ?_⟩
  · intro x hx _ _
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    simp [Mem.upd, hx.1, hx.2.2.1, hx.2.2.2]
  · intro x hx _ _
    have h1 : x ≠ pp := by rintro rfl; rw [hmP] at hx; cases hx
    have h2 : x ≠ sp := by rintro rfl; rw [hsb0] at hx; cases hx
    have h3 : x ≠ ob := by rintro rfl; rw [hmO] at hx; cases hx
    simp [Mem.upd, h1, h2, h3, hx]
  · rw [← hB]
    have htk : ∀ (B : Block) (q : Nat) (bs : Block), oo ≤ q → oo ≤ B.length →
        (splice B q bs).take oo = B.take oo := by
      intro B q bs h1 h2
      unfold splice
      rw [List.append_assoc, List.take_append, List.take_take, Nat.min_eq_left h1, List.length_take]
      rw [show oo - min q B.length = 0 by omega]; simp
    rw [htk _ _ _ (Nat.le_refl _) (by omega), htk _ _ _ (by omega) (by omega)]

private theorem np_store_f64 {lc : Locals} {m : Mem} {addrE valE : Expr} {b q : Nat} {blk : Block}
    {v : Nat} (ha : EvE Gen.prog ⟨lc, m, false⟩ addrE (.ptr b q))
    (hv : EvE Gen.prog ⟨lc, m, false⟩ valE (.f64 v)) (hm : m b = some blk) (hq : q + 8 ≤ blk.length) :
    ExS Gen.prog ⟨lc, m, false⟩ (.store .f64 addrE valE) .normal
      ⟨lc, m.upd b (splice blk q (encodeLE 8 v)), false⟩ :=
  ExS.store ha hv rfl (store_u64_fld hm hq v)

private theorem np_load_f64 {lc : Locals} {m : Mem} {addrE : Expr} {b q : Nat} {blk : Block}
    {v : Nat} (ha : EvE Gen.prog ⟨lc, m, false⟩ addrE (.ptr b q)) (hm : m b = some blk)
    (hf : Fld blk q v) : EvE Gen.prog ⟨lc, m, false⟩ (.load .f64 addrE) (.f64 v) := by
  refine EvE.load ha ?_
  have h8 : q + 8 ≤ blk.length := hf.1
  have hv : v < 256 ^ 8 := by have := hf.2.2; simpa using this
  simp only [load, readBytes, hm, Ty.size, h8, ite_true, Res.bind_eq, Res.bind_ok]
  rw [hf.2.1, decodeLE_encodeLE, Nat.mod_eq_of_lt hv]; rfl

private theorem splice_splice_same {blk : Block} {o : Nat} {a b : Block} (hab : a.length = b.length)
    (h : o + a.length ≤ blk.length) : splice (splice blk o a) o b = splice blk o b := by
  unfold splice
  have h1 : (blk.take o).length = o := by rw [List.length_take]; omega
  have e1 : (blk.take o ++ a ++ blk.drop (o + a.length)).take o = blk.take o := by
    rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have e2 : (blk.take o ++ a ++ blk.drop (o + a.length)).drop (o + b.length) = blk.drop (o + b.length) := by
    rw [← hab, show o + a.length = (blk.take o ++ a).length by rw [List.length_append, h1],
      List.drop_left]
  rw [e1, e2]

/-- A number literal together with its value. -/
def parseNumberValue (f32 : Bool) (S : Bytes) : Option (Value × Bytes) :=
  match parseNumber S with
  | none => none
  | some (n, rest) => (numberValue f32 n).map fun v => (v, rest)

/-- **`tg3json__parse_number`** (fid 106) refines `Json.parseNumber` followed by
    `Json.numberValue`: it fails exactly on malformed literals and on reals that
    overflow binary64, and otherwise stores the value and advances `cur`. -/
theorem parse_number_correct {lc : Locals} {m : Mem} {pp pb sp ob : Nat} {inp : Bytes} {V : PV}
    {k0 e oo : Nat} {f32 : Bool} (T : TreeCtx m pp pb sp ob inp V k0 e oo f32)
    (h0 : lc 0 = some (.ptr pp 0)) (h1 : lc 1 = some (.ptr ob oo)) (h2 : lc 2 = some (.ptr sp 0)) :
    match parseNumberValue f32 (List.take (e - k0) (List.drop k0 inp)) with
    | none => ∃ lc' m' V', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_number.body
        (.ret (some (.int IntTy.i32 0))) ⟨lc', m', false⟩ ∧
        TreeFailFrame m m' pp pb sp ob inp V V'
    | some (v, rest) => ∃ lc' m' V', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_number.body
        (.ret (some (.int IntTy.i32 1))) ⟨lc', m', false⟩ ∧
        TreeOutFrame m m' pp pb sp ob inp V V' oo v [] ∧ CurAt V' pb (e - rest.length) := by
  have T0 := T
  obtain ⟨⟨hmP, hW, hmI, hppb, hpM, hbM, hpb, hil, hAI⟩, hE, hBZ, hpf, hCur, hEnd, hke, he,
    ⟨sblk, hsb, hsbl⟩, ⟨oblk, hob, hobl⟩, hpsp, hpbsp, hobsp, hspM, hpob, hpbob, hobM, hlit,
    l1, l2, l3, l4⟩ := T
  have hk0 : k0 < 4294967296 := by omega
  have C : NpC lc m pp pb inp V e k0 :=
    ⟨h0, hmP, hW, hE, hCur, hEnd, hpb, by omega, hmI, he, hk0⟩
  have hs := np_scan C hke
  unfold parseNumberValue
  change match (match parseNumber (npSuffix inp e k0) with
    | none => none
    | some (n, rest) => (numberValue f32 n).map fun v => (v, rest)) with
    | none => _
    | some (v, rest) => _
  cases hp : parseNumber (npSuffix inp e k0) with
  | none =>
    rw [hp] at hs; obtain ⟨l', h⟩ := hs
    exact ⟨l', _, _, h, np_fail_frame T0 hsb hsbl (fun _ _ => rfl)⟩
  | some t =>
    obtain ⟨n, rest⟩ := t
    rw [hp] at hs
    obtain ⟨l, pre, g0, g1, g2, g3, g4, g5⟩ := hs
    rw [h0] at g0; rw [h1] at g1; rw [h2] at g2
    -- the consumed span
    obtain ⟨P, hS, hP⟩ := parseNumber_prefix hp
    have hlen := npSuffix_length (inp := inp) hke he
    have hrl : P.length + rest.length = e - k0 := by rw [← hlen, hS, List.length_append]
    generalize hq : e - rest.length = q at g4
    have hkq : k0 ≤ q := by omega
    have hqe : q ≤ e := by omega
    have hspan : List.take (q - k0) (List.drop k0 inp) = P := by
      have h1 := congrArg (List.take P.length) hS
      rw [List.take_left, npSuffix, List.take_take] at h1
      rw [← h1]; congr 1; omega
    have hoaddr : ∀ {l : Locals} {m : Mem} {blk : Block}, l 1 = some (.ptr ob oo) →
        m ob = some blk → oo + 24 ≤ blk.length →
        EvE Gen.prog ⟨l, m, false⟩ npOutField (.ptr ob (oo + 8)) := by
      intro l m blk hl hm hb
      have := evFieldShift (off := 0) (evFieldShift (off := 8) (evVarL (rr := false) hl) hm (by omega))
        hm (by omega)
      simpa [npOutField] using this
    -- the real-number path, from any state that agrees up to `ok`
    have hreal : ∀ (l : Locals), l 0 = some (.ptr pp 0) → l 1 = some (.ptr ob oo) →
        l 2 = some (.ptr sp 0) → l 3 = some (.ptr pb k0) → l 4 = some (.ptr pb q) →
        n.intValue = none →
        (∀ {o s}, ExS Gen.prog ⟨l, m, false⟩ npRealBranch o s →
          ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_number.body o s) →
        match ((numberValue f32 n).map fun v => (v, rest)) with
        | none => ∃ lc' m' V', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_number.body
            (.ret (some (.int IntTy.i32 0))) ⟨lc', m', false⟩ ∧
            TreeFailFrame m m' pp pb sp ob inp V V'
        | some (v, rest) => ∃ lc' m' V', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_number.body
            (.ret (some (.int IntTy.i32 1))) ⟨lc', m', false⟩ ∧
            TreeOutFrame m m' pp pb sp ob inp V V' oo v [] ∧ CurAt V' pb (e - rest.length) := by
      intro l a0 a1 a2 a3 a4 hiv pre
      have hc := parse_f64_c_correct
        (frameLocals Gen.tg3json__parse_f64_c.params [.ptr pb k0, .ptr pb q, .ptr ob (oo + 8), .ptr sp 0])
        m pb k0 q inp sp sblk ob (oo + 8) oblk rfl rfl rfl rfl hmI hsb hob hpbsp.symm hobsp.symm hpbob
        hkq (by omega) (by omega) (by omega) hsbl
      dsimp only at hc
      rw [hspan] at hc
      have hargs : EvArgs Gen.prog ⟨l, m, false⟩ [(.var 3), (.var 4), npOutField, (.var 2)]
          [.ptr pb k0, .ptr pb q, .ptr ob (oo + 8), .ptr sp 0] :=
        EvArgs.cons (evVarL a3) (EvArgs.cons (evVarL a4) (EvArgs.cons (hoaddr a1 hob hobl)
          (EvArgs.cons (evVarL a2) EvArgs.nil)))
      rw [numberValue_real hP hiv]
      cases hx : parseF64Spec P with
      | none =>
        rw [hx] at hc
        obtain ⟨_, m1, sb1, hbody, -, hs1, hsl1, -, hk1⟩ := hc
        have hcall := ExS.call_dst (d := 6) (f := 100) hargs rfl rfl hbody
        have hm1P : m1 pp = some V.enc := by rw [hk1 pp hpsp]; exact hmP
        have herr := np_error_exs (lc := l.upd 6 (.int IntTy.i32 0)) (m := m1) (by simp [Locals.upd, a0])
          hm1P hW hE hCur hpb hk0
        have hnot := np_evLnotFalse0 (evVarL (lc := l.upd 6 (.int IntTy.i32 0)) (m := m1) (rr := false)
          (j := 6) (by simp [Locals.upd]))
        exact ⟨_, _, _, pre (ExS.seq hcall (ExS.seq_ret (ExS.ite (bc := true) hnot
          (truthy_boolVal true) herr))), np_fail_frame T0 hs1 hsl1 hk1⟩
      | some x =>
        rw [hx] at hc
        obtain ⟨_, m1, sb1, hbody, ho1, hs1, hsl1, -, hk1⟩ := hc
        have hcall := ExS.call_dst (d := 6) (f := 100) hargs rfl rfl hbody
        have hm1P : m1 pp = some V.enc := by rw [hk1 pp hpsp hpob]; exact hmP
        let l6 := l.upd 6 (.int IntTy.i32 1)
        have b0 : l6 0 = some (.ptr pp 0) := by simp [l6, Locals.upd, a0]
        have b1 : l6 1 = some (.ptr ob oo) := by simp [l6, Locals.upd, a1]
        have b4 : l6 4 = some (.ptr pb q) := by simp [l6, Locals.upd, a4]
        have hnot := np_evLnotFalse1 (evVarL (lc := l6) (m := m1) (rr := false)
          (j := 6) (by simp [l6, Locals.upd]))
        have hskip : ExS Gen.prog ⟨l6, m1, false⟩ (.ite (.un .lnot ⟨32, true⟩ (.var 6)) npErrStmt .skip)
            .normal ⟨l6, m1, false⟩ := ExS.ite (bc := false) hnot (truthy_boolVal false) ExS.skip
        have hsl : ∀ w, (splice oblk (oo + 8) (encodeLE 8 w)).length = oblk.length := fun w =>
          splice_length _ _ _ (by rw [encodeLE_length]; omega)
        have hpfE := np_evParserPf b0 hm1P hW (by rw [hpf]; split <;> decide)
        -- finiteness and the zero-mantissa case
        have hxf : x.Finite ∧ (n.mantissa = 0 → ∃ s, x = ⟨s, 0, 0⟩) := by
          unfold parseF64Spec at hx
          simp only [hP, if_true] at hx
          by_cases hm0 : n.mantissa = 0
          · rw [if_pos hm0] at hx; cases hx
            exact ⟨⟨Nat.zero_lt_succ _, Nat.two_pow_pos _⟩, fun _ => ⟨_, rfl⟩⟩
          · rw [if_neg hm0] at hx
            exact ⟨(roundToBinary64_some hx).1.1, fun h => absurd h hm0⟩
        have hbx := b64Bits_lt hxf.1
        have done : ∀ (w : Nat) (y : Binary64) (m2 : Mem), w = b64Bits y → w < 18446744073709551616 →
            ExS Gen.prog ⟨l6, m1, false⟩ npF32Ite .normal ⟨l6, m2, false⟩ →
            m2 = m1.upd ob (splice oblk (oo + 8) (encodeLE 8 w)) →
            ∃ lc' m' V', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_number.body
              (.ret (some (.int IntTy.i32 1))) ⟨lc', m', false⟩ ∧
              TreeOutFrame m m' pp pb sp ob inp V V' oo (.real y) [] ∧ CurAt V' pb (e - rest.length) := by
          intro w y m2 hw hwl hf hm2
          subst hm2
          have hfin := np_finish (k := 3) (V := V) (blk := splice oblk (oo + 8) (encodeLE 8 w)) b0 b1 b4 (m := m1.upd ob (splice oblk (oo + 8) (encodeLE 8 w)))
            (by simp [Mem.upd, hpob, hm1P]) (by simp) (by rw [hsl]; exact hobl) hpob (by decide)
          refine ⟨_, _, _, pre (ExS.seq hcall (ExS.seq hskip (ExS.seq hf hfin))),
            np_ok_frame T0 (sblk := sb1) (oblk := oblk) (w := w) (k := 3) (q := q)
              (by simp [Mem.upd, hobsp.symm, hs1]) hsl1 hob (by simp) ?_ (by omega) hwl (by decide) ?_,
            by rw [hq]; rfl⟩
          · intro b h1 h2; simp [Mem.upd, h2, hk1 b h1 h2]
          · intro m' blk a b c d f; rw [hw] at f; exact ValAt.real a b c d f
        cases f32 with
        | false =>
          have hpf0 : V.pf = 0 := by simpa using hpf
          rw [hpf0] at hpfE
          exact done (b64Bits x) x m1 rfl hbx
            (ExS.ite (bc := false) hpfE (truthy_boolVal false) ExS.skip)
            (by rw [Mem.upd_of_same ho1])
        | true =>
          have hpf1 : V.pf = 1 := by simpa using hpf
          rw [hpf1] at hpfE
          have hoa := hoaddr (l := l6) (m := m1) b1 ho1 (by rw [hsl]; exact hobl)
          have hf1 : Fld (splice oblk (oo + 8) (encodeLE 8 (b64Bits x))) (oo + 8) (b64Bits x) :=
            Fld.splice_same (by omega) hbx
          have hcl := b64Bits_castF64ToF32_lt hxf.1
          have hval := EvE.f64FromBits (f64_to_f32_ev hxf.1 (EvE.f64ToBits (np_load_f64 hoa ho1 hf1) rfl))
            rfl
          rw [Nat.mod_eq_of_lt hcl] at hval
          have hst := np_store_f64 hoa hval ho1 (by rw [hsl]; omega)
          rw [splice_splice_same (by rw [encodeLE_length, encodeLE_length])
            (by rw [encodeLE_length]; omega)] at hst
          have hrun : ExS Gen.prog ⟨l6, m1, false⟩ npF32Ite .normal
              ⟨l6, m1.upd ob (splice oblk (oo + 8) (encodeLE 8 (b64Bits (castF64ToF32 x)))), false⟩ :=
            ExS.ite (bc := true) hpfE (truthy_boolVal true) hst
          by_cases hm0 : n.mantissa = 0
          · obtain ⟨s, rfl⟩ := hxf.2 hm0
            have := done _ (⟨s, 0, 0⟩ : Binary64) _ (b64Bits_castF64ToF32_zero s) hcl hrun rfl
            simpa [hm0] using this
          · have := done _ (castF64ToF32 x) _ rfl hcl hrun rfl
            simpa [hm0] using this
    change match ((numberValue f32 n).map fun v => (v, rest)) with
      | none => _
      | some (v, rest) => _
    have h5E := evVarL (m := m) (rr := false) g5
    by_cases hi : n.isIntLexeme = true
    · simp only [hi, if_true] at h5E
      have hc := parse_int64_span_correct
        (frameLocals Gen.tg3json__parse_int64_span.params [.ptr pb k0, .ptr pb q, .ptr ob (oo + 8)])
        m pb k0 q inp ob (oo + 8) oblk rfl rfl rfl hmI (by omega) hkq hob (by omega)
      rw [hspan, parseInt64Span_of_int hP hi] at hc
      have hargs : EvArgs Gen.prog ⟨l, m, false⟩ [(.var 3), (.var 4), npOutField]
          [.ptr pb k0, .ptr pb q, .ptr ob (oo + 8)] :=
        EvArgs.cons (evVarL g3) (EvArgs.cons (evVarL g4) (EvArgs.cons (hoaddr g1 hob hobl) EvArgs.nil))
      have hnot := np_evLnotFalse0 h5E
      cases hv : n.intValue with
      | some z =>
        rw [hv] at hc; obtain ⟨_, hbody⟩ := hc
        have hcall := ExS.call_dst (d := 6) (f := 73) hargs rfl rfl hbody
        let l6 := l.upd 6 (.int IntTy.i32 1)
        have hsl : (splice oblk (oo + 8) (encodeLE 8 (IntTy.i64.wrap z))).length = oblk.length :=
          splice_length _ _ _ (by rw [encodeLE_length]; omega)
        have hwl : IntTy.i64.wrap z < 18446744073709551616 := by
          unfold IntTy.wrap
          simp only [IntTy.modulus, IntTy.i64]
          have h1 : 0 ≤ z % (((2 ^ 64 : Nat)) : Int) := Int.emod_nonneg _ (by decide)
          have h2 : z % (((2 ^ 64 : Nat)) : Int) < 18446744073709551616 :=
            Int.emod_lt_of_pos _ (by decide)
          omega
        have hfin := np_finish (lc := l6) (pp := pp) (ob := ob) (oo := oo) (pb := pb) (q := q) (V := V)
          (k := 2) (blk := splice oblk (oo + 8) (encodeLE 8 (IntTy.i64.wrap z)))
          (m := m.upd ob (splice oblk (oo + 8) (encodeLE 8 (IntTy.i64.wrap z))))
          (by simp [l6, Locals.upd, g0]) (by simp [l6, Locals.upd, g1]) (by simp [l6, Locals.upd, g4])
          (by simp [Mem.upd, hpob, hmP]) (by simp) (by rw [hsl]; exact hobl) hpob (by decide)
        have hok := evVarL (lc := l6) (rr := false)
          (m := m.upd ob (splice oblk (oo + 8) (encodeLE 8 (IntTy.i64.wrap z))))
          (j := 6) (v := .int IntTy.i32 1) (by simp [l6, Locals.upd])
        have hnv : numberValue f32 n = some (.int z) := by unfold numberValue; rw [hv]
        rw [hnv]
        refine ⟨_, _, _, pre _ _ (ExS.seq_ret (ExS.ite (bc := true) hnot (truthy_boolVal true)
          (ExS.seq hcall (ExS.ite (bc := true) hok (truthy_boolVal true) hfin)))),
          np_ok_frame T0 (sblk := sblk) (oblk := oblk) (w := IntTy.i64.wrap z) (k := 2) (q := q)
            (by simp [Mem.upd, hobsp.symm, hsb]) hsbl hob (by simp) ?_ (by omega) hwl (by decide) ?_,
          by rw [hq]; rfl⟩
        · intro b h1 h2; simp [Mem.upd, h2]
        · intro m' blk a b c d f; exact ValAt.int a b c d f
      | none =>
        rw [hv] at hc; obtain ⟨_, hbody⟩ := hc
        have hcall := ExS.call_dst (d := 6) (f := 73) hargs rfl rfl hbody
        let l6 := l.upd 6 (.int IntTy.i32 0)
        have hok := evVarL (lc := l6) (rr := false) (m := m)
          (j := 6) (v := .int IntTy.i32 0) (by simp [l6, Locals.upd])
        exact hreal l6 (by simp [l6, Locals.upd, g0]) (by simp [l6, Locals.upd, g1])
          (by simp [l6, Locals.upd, g2]) (by simp [l6, Locals.upd, g3]) (by simp [l6, Locals.upd, g4]) hv
          (fun h => pre _ _ (ExS.seq (ExS.ite (bc := true) hnot (truthy_boolVal true)
            (ExS.seq hcall (ExS.ite (bc := false) hok (truthy_boolVal false) ExS.skip))) h))
    · simp only [hi, Bool.false_eq_true, if_false] at h5E
      have hnot := np_evLnotFalse1 h5E
      exact hreal l g0 g1 g2 g3 g4 (by simp [NumberLexeme.intValue, hi])
        (fun h => pre _ _ (ExS.seq (ExS.ite (bc := false) hnot (truthy_boolVal false) ExS.skip) h))

end GlTF.C.Proofs
