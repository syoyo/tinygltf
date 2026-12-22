import GlTF.C.Proofs.T2Spec
import GlTF.C.Proofs.T3Data
namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Glb
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem u64_toNat_lt (x : UInt64) : x.toNat < 18446744073709551616 := x.toBitVec.isLt
theorem u32_toNat_lt (x : UInt32) : x.toNat < 4294967296 := x.toBitVec.isLt

theorem loadIntAt (m : Mem) (bf off : Nat) (blk : Block) (t : IntTy) (w v : Nat)
    (hw : t.width / 8 = w) (hm : m bf = some blk) (hq : off + w ≤ blk.length)
    (hv : v < 256 ^ w)
    (he : List.take w (List.drop off blk) = encodeLE w v) :
    load m (Ty.int t) (.ptr bf off) = .ok (.int t v) := by
  simp [load, readBytes, decodeLE_encodeLE, IntTy.toInt, IntTy.bytes, Ty.size,
    Nat.mod_eq_of_lt hv, hm, hq, hw, he]

theorem evLoadIntAt (loc : Locals) (m : Mem) (ro : Bool) (e : Expr) (bf off : Nat)
    (blk : Block) (t : IntTy) (w v : Nat)
    (hev : EvE Gen.prog ⟨loc, m, ro⟩ e (.ptr bf off))
    (hw : t.width / 8 = w) (hm : m bf = some blk) (hq : off + w ≤ blk.length)
    (hv : v < 256 ^ w)
    (he : List.take w (List.drop off blk) = encodeLE w v) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.load (.int t) e) (.int t v) :=
  EvE.load hev (loadIntAt m bf off blk t w v hw hm hq hv he)

theorem evFieldU64 (loc : Locals) (m : Mem) (ro : Bool) (i bf q : Nat) (blk : Block)
    (hp : loc i = some (.ptr bf q)) (hm : m bf = some blk)
    (o v : Nat) (hq : q + o + 8 ≤ blk.length) (hv : v < 18446744073709551616)
    (he : List.take 8 (List.drop (q + o) blk) = encodeLE 8 v) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.load (.int IntTy.u64) (.field (.var i) o)) (.int IntTy.u64 v) :=
  evLoadIntAt loc m ro _ bf (q + o) blk IntTy.u64 8 v
    (evFieldPtr loc m ro i bf q blk hp hm o (by omega)) rfl hm hq hv he

theorem evFieldU32 (loc : Locals) (m : Mem) (ro : Bool) (i bf q : Nat) (blk : Block)
    (hp : loc i = some (.ptr bf q)) (hm : m bf = some blk)
    (o v : Nat) (hq : q + o + 4 ≤ blk.length) (hv : v < 4294967296)
    (he : List.take 4 (List.drop (q + o) blk) = encodeLE 4 v) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.load (.int IntTy.u32) (.field (.var i) o)) (.int IntTy.u32 v) :=
  evLoadIntAt loc m ro _ bf (q + o) blk IntTy.u32 4 v
    (evFieldPtr loc m ro i bf q blk hp hm o (by omega)) rfl hm hq hv he

theorem evFieldI32 (loc : Locals) (m : Mem) (ro : Bool) (i bf q : Nat) (blk : Block)
    (hp : loc i = some (.ptr bf q)) (hm : m bf = some blk)
    (o v : Nat) (hq : q + o + 4 ≤ blk.length) (hv : v < 4294967296)
    (he : List.take 4 (List.drop (q + o) blk) = encodeLE 4 v) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.load (.int IntTy.i32) (.field (.var i) o)) (.int IntTy.i32 v) :=
  evLoadIntAt loc m ro _ bf (q + o) blk IntTy.i32 4 v
    (evFieldPtr loc m ro i bf q blk hp hm o (by omega)) rfl hm hq hv he

theorem evField2Load (loc : Locals) (m : Mem) (ro : Bool) (i bf q : Nat) (blk : Block)
    (hp : loc i = some (.ptr bf q)) (hm : m bf = some blk)
    (o1 o2 : Nat) (t : IntTy) (w v : Nat)
    (hw : t.width / 8 = w) (hq : q + o1 + o2 + w ≤ blk.length) (hv : v < 256 ^ w)
    (he : List.take w (List.drop (q + o1 + o2) blk) = encodeLE w v) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.load (.int t) (.field (.field (.var i) o1) o2)) (.int t v) := by
  have hf1 := evFieldPtr loc m ro i bf q blk hp hm o1 (by omega)
  have hf2 : EvE Gen.prog ⟨loc, m, ro⟩
      (.field (.field (.var i) o1) o2) (.ptr bf (q + o1 + o2)) := by
    refine EvE.field hf1 ?_
    simp [ptrAddN, hm, show q + o1 + o2 ≤ blk.length by omega]
  exact evLoadIntAt loc m ro _ bf (q + o1 + o2) blk t w v hf2 hw hm hq hv he

theorem evField3Load (loc : Locals) (m : Mem) (ro : Bool) (i bf q : Nat) (blk : Block)
    (hp : loc i = some (.ptr bf q)) (hm : m bf = some blk)
    (o1 o2 o3 : Nat) (t : IntTy) (w v : Nat)
    (hw : t.width / 8 = w) (hq : q + o1 + o2 + o3 + w ≤ blk.length) (hv : v < 256 ^ w)
    (he : List.take w (List.drop (q + o1 + o2 + o3) blk) = encodeLE w v) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.load (.int t) (.field (.field (.field (.var i) o1) o2) o3)) (.int t v) := by
  have hf1 := evFieldPtr loc m ro i bf q blk hp hm o1 (by omega)
  have hf2 : EvE Gen.prog ⟨loc, m, ro⟩
      (.field (.field (.var i) o1) o2) (.ptr bf (q + o1 + o2)) := by
    refine EvE.field hf1 ?_
    simp [ptrAddN, hm, show q + o1 + o2 ≤ blk.length by omega]
  have hf3 : EvE Gen.prog ⟨loc, m, ro⟩
      (.field (.field (.field (.var i) o1) o2) o3) (.ptr bf (q + o1 + o2 + o3)) := by
    refine EvE.field hf2 ?_
    simp [ptrAddN, hm, show q + o1 + o2 + o3 ≤ blk.length by omega]
  exact evLoadIntAt loc m ro _ bf (q + o1 + o2 + o3) blk t w v hf3 hw hm hq hv he

theorem evLoadPtrQ (loc : Locals) (m : Mem) (ro : Bool) (i bf q : Nat) (blk : Block)
    (hp : loc i = some (.ptr bf q)) (hm : m bf = some blk)
    (o : Nat) (pb : Loc) (hq : q + o + 8 ≤ blk.length) (hpb : pb.Ok)
    (he : List.take 8 (List.drop (q + o) blk) = encodeLE 8 (ptrPack (.ptr pb.b pb.o))) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.load .ptr (.field (.var i) o)) (.ptr pb.b pb.o) := by
  have hf := evFieldPtr loc m ro i bf q blk hp hm o (by omega)
  have hpval : ptrPack (.ptr pb.b pb.o) < 256 ^ 8 := Loc.pack_lt hpb
  have hload : load m .ptr (.ptr bf (q + o)) = .ok (.ptr pb.b pb.o) := by
    have h := load_ptr_of_block m bf blk (q + o) (ptrPack (.ptr pb.b pb.o)) hm (by omega) hpval he
    rw [ptrUnpack_pack pb.b pb.o hpb.1 (by have := hpb.2; omega)] at h
    exact h
  exact EvE.load hf hload

theorem evIndexPtrVar (loc : Locals) (m : Mem) (ro : Bool) (j bf q off : Nat) (blk : Block)
    (base : Expr) (stride : Nat)
    (hb : EvE Gen.prog ⟨loc, m, ro⟩ base (.ptr bf q))
    (hj : loc j = some (.int IntTy.u32 off))
    (hq : q + off * stride ≤ blk.length) (hm : m bf = some blk) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.index base (.var j) stride) (.ptr bf (q + off * stride)) := by
  refine EvE.index hb (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := j) hj) ?_
  simp [ptrAddN, hm, hq, IntTy.u32]

theorem evalBin_gt_u64_gen (a c : Nat) (ha : a < 18446744073709551616)
    (hc : c < 18446744073709551616) :
    evalBin .gt (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 c)
      = .ok (boolVal (a > c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem evalCast_u64_u32_zero : evalCast IntTy.u64 (.int IntTy.u32 0)
    = .ok (.int IntTy.u64 0) := by
  simp [evalCast, IntTy.u64, IntTy.u32, IntTy.modulus]

theorem evalCast_u64_u64_of_lt (v : Nat) (hv : v < 18446744073709551616) :
    evalCast IntTy.u64 (.int IntTy.u64 v) = .ok (.int IntTy.u64 v) := by
  simp [evalCast, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt hv]

theorem evalCast_u32_u32_of_lt (v : Nat) (hv : v < 4294967296) :
    evalCast IntTy.u32 (.int IntTy.u32 v) = .ok (.int IntTy.u32 v) := by
  simp [evalCast, IntTy.u32, IntTy.modulus, Nat.mod_eq_of_lt hv]

theorem EvE.land_bool {p : Prog} {s : State} {a b : Expr} {ba bb : Bool}
    (ha : EvE p s a (boolVal ba)) (hb : EvE p s b (boolVal bb)) :
    EvE p s (.land a b) (boolVal (ba && bb)) := by
  cases ba
  · have h := EvE.land_false (p := p) (s := s) (b := b) ha (truthy_boolVal false)
    simpa using h
  · have h := EvE.land_true (p := p) (s := s) ha (truthy_boolVal true) hb (truthy_boolVal bb)
    simpa using h

theorem EvE.lor_bool {p : Prog} {s : State} {a b : Expr} {ba bb : Bool}
    (ha : EvE p s a (boolVal ba)) (hb : EvE p s b (boolVal bb)) :
    EvE p s (.lor a b) (boolVal (ba || bb)) := by
  cases ba
  · have h := EvE.lor_false (p := p) (s := s) ha (truthy_boolVal false) hb (truthy_boolVal bb)
    simpa using h
  · have h := EvE.lor_true (p := p) (s := s) (b := b) ha (truthy_boolVal true)
    simpa using h

/-! ## `tg3__buffer_ok` -/

theorem buffer_ok_correct (loc : Locals) (m : Mem) (ro : Bool) (bp q : Nat) (blk : Block)
    (b : Buffer)
    (h0 : loc 0 = some (.ptr bp q)) (hm : m bp = some blk)
    (hblk : q + 40 ≤ blk.length)
    (hbyte : List.take 8 (List.drop (q + 16) blk) = encodeLE 8 b.byteLength.toNat)
    (hdata : List.take 8 (List.drop (q + 32) blk) = encodeLE 8 b.dataCount.toNat) :
    ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__buffer_ok.body
      (.ret (some (.int IntTy.i32 (if Validate.bufferOk b then 1 else 0))))
      ⟨loc, m, ro⟩ := by
  have hbody : Gen.tg3__buffer_ok.body =
      (.seq
        (.ite (.land
          (.bin .gt (some IntTy.u64)
            (.load (.int IntTy.u64) (.field (.field (.var 0) 24) 8))
            (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
          (.bin .gt (some IntTy.u64)
            (.load (.int IntTy.u64) (.field (.var 0) 16))
            (.load (.int IntTy.u64) (.field (.field (.var 0) 24) 8))))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        (.ret (some (.const (.int IntTy.i32 1))))) := rfl
  rw [hbody]
  let dc : Nat := b.dataCount.toNat
  let bl : Nat := b.byteLength.toNat
  have hdcE : EvE Gen.prog ⟨loc, m, ro⟩
      (.load (.int IntTy.u64) (.field (.field (.var 0) 24) 8))
      (.int IntTy.u64 dc) :=
    evField2Load loc m ro 0 bp q blk h0 hm 24 8 IntTy.u64 8 dc rfl
      (by show q + 24 + 8 + 8 ≤ blk.length; omega) (u64_toNat_lt _) (by
        show List.take 8 (List.drop (q + 24 + 8) blk) = encodeLE 8 dc
        simpa [dc] using hdata)
  have hcast0 : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
    EvE.cast (EvE.const _) evalCast_u64_i32_zero
  have hgtD : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .gt (some IntTy.u64)
        (.load (.int IntTy.u64) (.field (.field (.var 0) 24) 8))
        (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
      (boolVal (dc > 0)) :=
    EvE.bin hdcE hcast0 (evalBin_gt_u64_gen dc 0 (u64_toNat_lt _) (by decide))
  have hblE : EvE Gen.prog ⟨loc, m, ro⟩
      (.load (.int IntTy.u64) (.field (.var 0) 16)) (.int IntTy.u64 bl) :=
    evFieldU64 loc m ro 0 bp q blk h0 hm 16 bl (by show q + 16 + 8 ≤ blk.length; omega)
      (u64_toNat_lt _) (by
        show List.take 8 (List.drop (q + 16) blk) = encodeLE 8 bl
        simpa [bl] using hbyte)
  have hgtB : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .gt (some IntTy.u64)
        (.load (.int IntTy.u64) (.field (.var 0) 16))
        (.load (.int IntTy.u64) (.field (.field (.var 0) 24) 8)))
      (boolVal (bl > dc)) :=
    EvE.bin hblE hdcE (evalBin_gt_u64_gen bl dc (u64_toNat_lt _) (u64_toNat_lt _))
  have hspecEq : Validate.bufferOk b =
      (decide (dc = 0) || decide (bl ≤ dc)) := by
    unfold Validate.bufferOk
    rw [u64_beq_lit b.dataCount 0 (by decide)]
    rfl
  by_cases hd0 : dc > 0
  · have hlandE : EvE Gen.prog ⟨loc, m, ro⟩
        (.land
          (.bin .gt (some IntTy.u64)
            (.load (.int IntTy.u64) (.field (.field (.var 0) 24) 8))
            (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
          (.bin .gt (some IntTy.u64)
            (.load (.int IntTy.u64) (.field (.var 0) 16))
            (.load (.int IntTy.u64) (.field (.field (.var 0) 24) 8))))
        (boolVal (decide (dc > 0) && decide (bl > dc))) :=
      EvE.land_bool hgtD hgtB
    by_cases hbd : bl > dc
    · have hbVal : (dc > 0 && bl > dc) = true := by simp [hd0, hbd]
      have htruth : truthy (boolVal (decide (dc > 0) && decide (bl > dc))) = .ok true := by
        rw [truthy_boolVal]; exact congrArg Res.ok hbVal
      have hite : ExS Gen.prog ⟨loc, m, ro⟩
          (.ite (.land
            (.bin .gt (some IntTy.u64)
              (.load (.int IntTy.u64) (.field (.field (.var 0) 24) 8))
              (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
            (.bin .gt (some IntTy.u64)
              (.load (.int IntTy.u64) (.field (.var 0) 16))
              (.load (.int IntTy.u64) (.field (.field (.var 0) 24) 8))))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          (.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ :=
        ExS.ite (bc := true) hlandE htruth (ExS.ret (EvE.const _))
      have hspec : (if Validate.bufferOk b then (1 : Nat) else 0) = 0 := by
        rw [hspecEq]
        have h01 : decide (dc = 0) = false := by
          rw [decide_eq_false_iff_not]; omega
        have h02 : decide (bl ≤ dc) = false := by
          rw [decide_eq_false_iff_not]; omega
        simp [h01, h02]
      rw [hspec]
      have hret := ExS.seq_ret (b := .ret (some (.const (.int IntTy.i32 1)))) hite
      simpa using hret
    · have hbVal : (dc > 0 && bl > dc) = false := by
        simp [hd0, show ¬ bl > dc by omega]
      have htruth : truthy (boolVal (decide (dc > 0) && decide (bl > dc))) = .ok false := by
        rw [truthy_boolVal]; exact congrArg Res.ok hbVal
      have hite : ExS Gen.prog ⟨loc, m, ro⟩
          (.ite (.land
            (.bin .gt (some IntTy.u64)
              (.load (.int IntTy.u64) (.field (.field (.var 0) 24) 8))
              (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
            (.bin .gt (some IntTy.u64)
              (.load (.int IntTy.u64) (.field (.var 0) 16))
              (.load (.int IntTy.u64) (.field (.field (.var 0) 24) 8))))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          .normal ⟨loc, m, ro⟩ :=
        ExS.ite (bc := false) hlandE htruth ExS.skip
      have hret := ExS.seq hite (ExS.ret (EvE.const (.int IntTy.i32 1)))
      have hspec : (if Validate.bufferOk b then (1 : Nat) else 0) = 1 := by
        rw [hspecEq]
        have h01 : decide (dc = 0) = false := by
          rw [decide_eq_false_iff_not]; omega
        have h02 : decide (bl ≤ dc) = true := by
          rw [decide_eq_true_eq]; omega
        simp [h01, h02]
      rw [hspec]
      exact hret
  · have hd0f : dc = 0 := by omega
    have hbVal : (dc > 0 && bl > dc) = false := by
      have h1 : decide (dc > 0) = false := decide_eq_false_iff_not.mpr hd0
      simp [h1]
    have htruth : truthy (boolVal (decide (dc > 0) && decide (bl > dc))) = .ok false := by
      rw [truthy_boolVal]; exact congrArg Res.ok hbVal
    have hlandE : EvE Gen.prog ⟨loc, m, ro⟩
        (.land
          (.bin .gt (some IntTy.u64)
            (.load (.int IntTy.u64) (.field (.field (.var 0) 24) 8))
            (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
          (.bin .gt (some IntTy.u64)
            (.load (.int IntTy.u64) (.field (.var 0) 16))
            (.load (.int IntTy.u64) (.field (.field (.var 0) 24) 8))))
        (boolVal (decide (dc > 0) && decide (bl > dc))) :=
      EvE.land_bool hgtD hgtB
    have hite : ExS Gen.prog ⟨loc, m, ro⟩
        (.ite (.land
          (.bin .gt (some IntTy.u64)
            (.load (.int IntTy.u64) (.field (.field (.var 0) 24) 8))
            (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
          (.bin .gt (some IntTy.u64)
            (.load (.int IntTy.u64) (.field (.var 0) 16))
            (.load (.int IntTy.u64) (.field (.field (.var 0) 24) 8))))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        .normal ⟨loc, m, ro⟩ :=
      ExS.ite (bc := false) hlandE htruth ExS.skip
    have hret := ExS.seq hite (ExS.ret (EvE.const (.int IntTy.i32 1)))
    have hspec : (if Validate.bufferOk b then (1 : Nat) else 0) = 1 := by
      rw [hspecEq]
      have h01 : decide (dc = 0) = true := by rw [decide_eq_true_eq]; omega
      simp [h01]
    rw [hspec]
    exact hret

theorem range_fits_correct_ro (loc : Locals) (m : Mem) (ro : Bool) (off len cap : Nat)
    (hoff : off < 18446744073709551616) (hlen : len < 18446744073709551616)
    (hcap : cap < 18446744073709551616)
    (h0 : loc 0 = some (.int IntTy.u64 off))
    (h1 : loc 1 = some (.int IntTy.u64 len))
    (h2 : loc 2 = some (.int IntTy.u64 cap)) :
    ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__range_fits.body
      (.ret (some (.int IntTy.i32 (if Validate.fits off len cap then 1 else 0))))
      ⟨loc, m, ro⟩ := by
  have hsub : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .sub (some IntTy.u64) (.const (.int IntTy.u64 18446744073709551615)) (.var 1))
      (.int IntTy.u64 (18446744073709551615 - len)) := by
    have h := EvE.bin (EvE.const _) (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 1) h1)
      (evalBin_sub_u64 18446744073709551615 len (by decide) hlen)
    have hv : (if len ≤ 18446744073709551615 then 18446744073709551615 - len
              else 18446744073709551615 + 18446744073709551616 - len)
        = 18446744073709551615 - len := (ite_eq_left (by omega))
    simpa [hv] using h
  have hgt : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .gt (some IntTy.u64) (.var 0)
        (.bin .sub (some IntTy.u64) (.const (.int IntTy.u64 18446744073709551615)) (.var 1)))
      (boolVal (off > 18446744073709551615 - len)) :=
    EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 0) h0) hsub (evalBin_gt_u64 off _ hoff (by omega))
  have hbody : Gen.tg3__range_fits.body =
      (.seq (.ite (.bin .gt (some IntTy.u64) (.var 0)
                    (.bin .sub (some IntTy.u64) (.const (.int IntTy.u64 18446744073709551615)) (.var 1)))
                   (.ret (some (.const (.int IntTy.i32 0)))) .skip)
            (.ret (some (.bin .le (some IntTy.u64)
              (.bin .add (some IntTy.u64) (.var 0) (.var 1)) (.var 2))))) := rfl
  rw [hbody]
  by_cases hov : off > 18446744073709551615 - len
  · have htruth : truthy (boolVal (decide (off > 18446744073709551615 - len))) = .ok true := by
      rw [truthy_boolVal]
      exact congrArg Res.ok (decide_eq_true_eq.mpr hov)
    have hite : ExS Gen.prog ⟨loc, m, ro⟩
        (.ite (.bin .gt (some IntTy.u64) (.var 0)
                (.bin .sub (some IntTy.u64) (.const (.int IntTy.u64 18446744073709551615)) (.var 1)))
               (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        (.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ :=
      ExS.ite (bc := true) hgt htruth (ExS.ret (EvE.const _))
    have hnf : Validate.fits off len cap = false := by
      unfold Validate.fits
      simp only [decide_eq_false_iff_not]
      omega
    rw [hnf]
    exact ExS.seq_ret hite
  · have htruth : truthy (boolVal (decide (off > 18446744073709551615 - len))) = .ok false := by
      rw [truthy_boolVal]
      exact congrArg Res.ok (decide_eq_false_iff_not.mpr hov)
    have hskip : ExS Gen.prog ⟨loc, m, ro⟩
        (.ite (.bin .gt (some IntTy.u64) (.var 0)
                (.bin .sub (some IntTy.u64) (.const (.int IntTy.u64 18446744073709551615)) (.var 1)))
               (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        .normal ⟨loc, m, ro⟩ :=
      ExS.ite (bc := false) hgt htruth ExS.skip
    have hadd : EvE Gen.prog ⟨loc, m, ro⟩
        (.bin .add (some IntTy.u64) (.var 0) (.var 1))
        (.int IntTy.u64 ((off + len) % 18446744073709551616)) :=
      EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 0) h0) (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 1) h1) (evalBin_add_u64' off len hoff hlen)
    have hsum : (off + len) % 18446744073709551616 = off + len := by
      rw [Nat.mod_eq_of_lt]; omega
    have hle : EvE Gen.prog ⟨loc, m, ro⟩
        (.bin .le (some IntTy.u64)
          (.bin .add (some IntTy.u64) (.var 0) (.var 1)) (.var 2))
        (boolVal (off + len ≤ cap)) := by
      have h := EvE.bin hadd (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 2) h2) (evalBin_le_u64 _ cap (by omega) hcap)
      simpa [hsum] using h
    have hret := ExS.seq hskip (ExS.ret hle)
    have hfit : Validate.fits off len cap = decide (off + len ≤ cap) := rfl
    rw [hfit]
    exact hret



theorem evCallRangeFits (loc : Locals) (m : Mem) (ro : Bool) (e0 e1 e2 : Expr)
    (off len cap : Nat)
    (hoff : off < 18446744073709551616) (hlen : len < 18446744073709551616)
    (hcap : cap < 18446744073709551616)
    (h0 : EvE Gen.prog ⟨loc, m, ro⟩ e0 (.int IntTy.u64 off))
    (h1 : EvE Gen.prog ⟨loc, m, ro⟩ e1 (.int IntTy.u64 len))
    (h2 : EvE Gen.prog ⟨loc, m, ro⟩ e2 (.int IntTy.u64 cap)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.call 20 [e0, e1, e2])
      (.int IntTy.i32 (if Validate.fits off len cap then 1 else 0)) := by
  have hfl0 : frameLocals Gen.tg3__range_fits.params
      [.int IntTy.u64 off, .int IntTy.u64 len, .int IntTy.u64 cap] 0
      = some (.int IntTy.u64 off) := by rfl
  have hfl1 : frameLocals Gen.tg3__range_fits.params
      [.int IntTy.u64 off, .int IntTy.u64 len, .int IntTy.u64 cap] 1
      = some (.int IntTy.u64 len) := by rfl
  have hfl2 : frameLocals Gen.tg3__range_fits.params
      [.int IntTy.u64 off, .int IntTy.u64 len, .int IntTy.u64 cap] 2
      = some (.int IntTy.u64 cap) := by rfl
  have hbody := range_fits_correct_ro
    (loc := frameLocals Gen.tg3__range_fits.params
      [.int IntTy.u64 off, .int IntTy.u64 len, .int IntTy.u64 cap])
    (m := m) (ro := true) off len cap hoff hlen hcap hfl0 hfl1 hfl2
  exact EvE.call (f := 20) (args := [e0, e1, e2])
    (vs := [.int IntTy.u64 off, .int IntTy.u64 len, .int IntTy.u64 cap])
    (fn := Gen.tg3__range_fits) (s' := _)
    (EvArgs.cons h0 (EvArgs.cons h1 (EvArgs.cons h2 EvArgs.nil))) rfl rfl hbody


theorem EvE.cond_true {p : Prog} {s : State} {c a b : Expr} {vc : Val} {bc : Bool} {v : Val}
    (hc : EvE p s c vc) (hbc : truthy vc = .ok bc) (hbcT : bc = true)
    (ha : EvE p s a v) : EvE p s (.cond c a b) v := by
  subst hbcT
  exact EvE.cond hc hbc ha

theorem EvE.cond_false {p : Prog} {s : State} {c a b : Expr} {vc : Val} {bc : Bool} {v : Val}
    (hc : EvE p s c vc) (hbc : truthy vc = .ok bc) (hbcF : bc = false)
    (hb : EvE p s b v) : EvE p s (.cond c a b) v := by
  subst hbcF
  exact EvE.cond hc hbc hb

theorem getIdx?_eq_none_of_neg {α : Type} (l : List α) (ix : Int32)
    (h : ix.toInt < 0) : GlTF.getIdx? l ix = none := by
  unfold GlTF.getIdx?
  have hnot : ¬ 0 ≤ ix.toInt := by omega
  simp [hnot]

theorem getIdx?_eq_getElem?_of_nonneg {α : Type} (l : List α) (ix : Int32)
    (h : 0 ≤ ix.toInt) : GlTF.getIdx? l ix = l[ix.toInt.toNat]? := by
  unfold GlTF.getIdx?
  simp [h]

theorem getIdx?_eq_none_of_ge {α : Type} (l : List α) (ix : Int32)
    (hge : 0 ≤ ix.toInt) (h : l.length ≤ ix.toInt.toNat) :
    GlTF.getIdx? l ix = none := by
  rw [getIdx?_eq_getElem?_of_nonneg l ix hge]
  rw [List.getElem?_eq_none (by omega)]

theorem getIdx?_eq_some_of_lt {α : Type} (l : List α) (ix : Int32)
    (hge : 0 ≤ ix.toInt) (hlt : ix.toInt.toNat < l.length) :
    GlTF.getIdx? l ix = some (l[ix.toInt.toNat]'hlt) := by
  rw [getIdx?_eq_getElem?_of_nonneg l ix hge]
  exact List.getElem?_eq_getElem hlt

structure BufArrayAt (m : Mem) (base : Loc) (blk : Block) (bs : List Buffer) : Prop where
  hm : m base.b = some blk
  hbnd : ∀ i (hi : i < bs.length), base.o + i * 128 + 40 ≤ blk.length
  hbyte : ∀ i (hi : i < bs.length),
    List.take 8 (List.drop (base.o + i * 128 + 16) blk) = encodeLE 8 (bs[i].byteLength.toNat)
  hdata : ∀ i (hi : i < bs.length),
    List.take 8 (List.drop (base.o + i * 128 + 32) blk) = encodeLE 8 (bs[i].dataCount.toNat)

theorem evIndexPtrSignedExpr (loc : Locals) (m : Mem) (ro : Bool) (bf q : Nat) (blk : Block)
    (base idxE : Expr) (off : Nat) (v : Nat) (stride : Nat)
    (hb : EvE Gen.prog ⟨loc, m, ro⟩ base (.ptr bf q))
    (hi : EvE Gen.prog ⟨loc, m, ro⟩ idxE (.int IntTy.i32 v)) (hv : v < 4294967296)
    (hval : IntTy.toInt IntTy.i32 v = (off : Int))
    (hq : q + off * stride ≤ blk.length) (hm : m bf = some blk) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.index base idxE stride) (.ptr bf (q + off * stride)) := by
  refine EvE.index hb hi ?_
  have hcast : (q : Int) + (off : Int) * (stride : Int) = ((q + off * stride : Nat) : Int) := by
    push_cast; rfl
  have hpos : 0 ≤ (q : Int) + (off : Int) * (stride : Int) := by
    rw [hcast]; exact_mod_cast Nat.zero_le (q + off * stride)
  have hle : (q : Int) + (off : Int) * (stride : Int) ≤ (blk.length : Int) := by
    rw [hcast]; exact_mod_cast hq
  have hpr : ptrAdd m (.ptr bf q) ((off : Int) * (stride : Int))
      = .ok (.ptr bf (q + off * stride)) := by
    unfold ptrAdd
    simp only [hm]
    rw [if_pos ⟨hpos, hle⟩, hcast, Int.toNat_natCast]
  show (if IntTy.i32.signed = true then
      ptrAdd m (.ptr bf q) (IntTy.toInt IntTy.i32 v * (stride : Int))
    else ptrAddN m (.ptr bf q) (v * stride)) = .ok (.ptr bf (q + off * stride))
  rw [show IntTy.i32.signed = true from rfl]
  simp only [eq_self_iff_true, if_true, hval]
  exact hpr

theorem buffer_view_ok_correct (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block) (bvbp bvq : Nat) (bvblk : Block)
    (mo : Model) (bv : BufferView) (bbase : Loc) (bblk : Block)
    (h0 : loc 0 = some (.ptr mp mq)) (hm : m mp = some mblk)
    (hmblk : mq + 52 ≤ mblk.length)
    (hbptr : 0 < mo.buffers.length → List.take 8 (List.drop (mq + 40) mblk) =
      encodeLE 8 (ptrPack (.ptr bbase.b bbase.o)))
    (hbbase : bbase.Ok)
    (hbcount : List.take 4 (List.drop (mq + 48) mblk) =
      encodeLE 4 mo.buffers.length)
    (hblen : mo.buffers.length < 4294967296)
    (hbufs : BufArrayAt m bbase bblk mo.buffers)
    (h1 : loc 1 = some (.ptr bvbp bvq)) (hbvblk : m bvbp = some bvblk)
    (hbvend : bvq + 40 ≤ bvblk.length)
    (hbvb : List.take 4 (List.drop (bvq + 16) bvblk) =
      encodeLE 4 (GlTF.wrap32 bv.buffer))
    (hbvo : List.take 8 (List.drop (bvq + 24) bvblk) =
      encodeLE 8 bv.byteOffset.toNat)
    (hbvl : List.take 8 (List.drop (bvq + 32) bvblk) =
      encodeLE 8 bv.byteLength.toNat) :
    ∃ s', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__buffer_view_ok.body
      (.ret (some (.int IntTy.i32
        (if Validate.bufferViewOk mo bv then 1 else 0)))) s' ∧ s'.mem = m := by
  have hbody : Gen.tg3__buffer_view_ok.body =
    (.seq
      (.ite (.lor
        (.bin .lt (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 1) 16))
          (.const (.int IntTy.i32 0)))
        (.bin .ge (some IntTy.u32)
          (.cast IntTy.u32 (.load (.int IntTy.i32) (.field (.var 1) 16)))
          (.load (.int IntTy.u32) (.field (.var 0) 48))))
        (.ret (some (.const (.int IntTy.i32 1)))) .skip)
      (.seq
        (.set 2 (.index (.load .ptr (.field (.var 0) 40))
          (.load (.int IntTy.i32) (.field (.var 1) 16)) 128))
        (.seq
          (.set 3 (.cond (.load (.int IntTy.u64) (.field (.var 2) 16))
            (.load (.int IntTy.u64) (.field (.var 2) 16))
            (.load (.int IntTy.u64) (.field (.field (.var 2) 24) 8))))
          (.ret (some (.call 20 [
            (.load (.int IntTy.u64) (.field (.var 1) 24)),
            (.load (.int IntTy.u64) (.field (.var 1) 32)),
            (.var 3)])))))) := rfl
  rw [hbody]
  let ix : Int32 := bv.buffer
  let iw : Nat := GlTF.wrap32 ix
  let condB : Bool := decide (ix.toInt < 0) || decide (iw ≥ mo.buffers.length)
  have hbvLoad : EvE Gen.prog ⟨loc, m, ro⟩
      (.load (.int IntTy.i32) (.field (.var 1) 16)) (.int IntTy.i32 iw) :=
    evFieldI32 loc m ro 1 bvbp bvq bvblk h1 hbvblk 16 iw
      (by omega) (t3_w32 ix) (by simpa [ix, iw] using hbvb)
  have hlt0 : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .lt (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 1) 16))
        (.const (.int IntTy.i32 0)))
      (boolVal (decide (IntTy.toInt IntTy.i32 (GlTF.wrap32 ix) < 0))) :=
    EvE.bin hbvLoad (EvE.const _) (evalBin_lt_i32_zero (GlTF.wrap32 ix) (t3_w32 ix))
  have hcast : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u32 (.load (.int IntTy.i32) (.field (.var 1) 16)))
      (.int IntTy.u32 (GlTF.wrap32 ix)) :=
    evCastI32ToU32 loc m ro _ _ (t3_w32 ix) hbvLoad
  have hcntLoad : EvE Gen.prog ⟨loc, m, ro⟩
      (.load (.int IntTy.u32) (.field (.var 0) 48)) (.int IntTy.u32 mo.buffers.length) :=
    evFieldU32 loc m ro 0 mp mq mblk h0 hm 48 mo.buffers.length
      (by omega) hblen hbcount
  have hgeLen : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .ge (some IntTy.u32)
        (.cast IntTy.u32 (.load (.int IntTy.i32) (.field (.var 1) 16)))
        (.load (.int IntTy.u32) (.field (.var 0) 48)))
      (boolVal (decide (GlTF.wrap32 ix ≥ mo.buffers.length))) :=
    EvE.bin hcast hcntLoad
      (evalBin_ge_u32 (GlTF.wrap32 ix) mo.buffers.length (t3_w32 ix) hblen)
  have hcondE : EvE Gen.prog ⟨loc, m, ro⟩
      (.lor
        (.bin .lt (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 1) 16))
          (.const (.int IntTy.i32 0)))
        (.bin .ge (some IntTy.u32)
          (.cast IntTy.u32 (.load (.int IntTy.i32) (.field (.var 1) 16)))
          (.load (.int IntTy.u32) (.field (.var 0) 48))))
      (boolVal condB) := by
    have h := EvE.lor_bool hlt0 hgeLen
    simpa [condB, ix, iw, toInt_i32_wrap32'] using h
  by_cases hbad : condB = true
  · have htruth : truthy (boolVal condB) = .ok true := by
      rw [truthy_boolVal]; exact congrArg Res.ok hbad
    have hspec : Validate.bufferViewOk mo bv = true := by
      by_cases hneg : ix.toInt < 0
      · unfold Validate.bufferViewOk
        rw [getIdx?_eq_none_of_neg mo.buffers ix hneg]
      · have hge : iw ≥ mo.buffers.length := by
          simpa [condB, hneg, decide_eq_false_iff_not] using hbad
        have hnn : 0 ≤ ix.toInt := by omega
        have hiw : iw = ix.toInt.toNat := by
          have := wrap32_eq_of_nonneg ix hnn
          omega
        unfold Validate.bufferViewOk
        rw [getIdx?_eq_none_of_ge mo.buffers ix hnn (by omega)]
    have hspecNat : (if Validate.bufferViewOk mo bv then (1 : Nat) else 0) = 1 := by
      simp [hspec]
    have hite : ExS Gen.prog ⟨loc, m, ro⟩
        (.ite (.lor
          (.bin .lt (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 1) 16))
            (.const (.int IntTy.i32 0)))
          (.bin .ge (some IntTy.u32)
            (.cast IntTy.u32 (.load (.int IntTy.i32) (.field (.var 1) 16)))
            (.load (.int IntTy.u32) (.field (.var 0) 48))))
          (.ret (some (.const (.int IntTy.i32 1)))) .skip)
        (.ret (some (.int IntTy.i32 1))) ⟨loc, m, ro⟩ :=
      ExS.ite (bc := true) hcondE htruth (ExS.ret (EvE.const _))
    rw [hspecNat]
    have hret := ExS.seq_ret (b := .seq
      (.set 2 (.index (.load .ptr (.field (.var 0) 40))
        (.load (.int IntTy.i32) (.field (.var 1) 16)) 128))
      (.seq
        (.set 3 (.cond (.load (.int IntTy.u64) (.field (.var 2) 16))
          (.load (.int IntTy.u64) (.field (.var 2) 16))
          (.load (.int IntTy.u64) (.field (.field (.var 2) 24) 8))))
        (.ret (some (.call 20 [
          (.load (.int IntTy.u64) (.field (.var 1) 24)),
          (.load (.int IntTy.u64) (.field (.var 1) 32)),
          (.var 3)]))))) hite
    exact ⟨⟨loc, m, ro⟩, hret, rfl⟩
  · have hcondF : condB = false := Bool.eq_false_iff.mpr hbad
    have htruth : truthy (boolVal condB) = .ok false := by
      rw [truthy_boolVal]; exact congrArg Res.ok hcondF
    have hnegF : ¬ ix.toInt < 0 := by
      intro hn
      apply hbad
      simp [condB, hn]
    have hnn : 0 ≤ ix.toInt := by omega
    have hiw : iw = ix.toInt.toNat := by
      have := wrap32_eq_of_nonneg ix hnn
      omega
    have hltLen : ix.toInt.toNat < mo.buffers.length := by
      by_cases h : ix.toInt.toNat < mo.buffers.length
      · exact h
      · exfalso
        have hge : iw ≥ mo.buffers.length := by omega
        have h1 : decide (ix.toInt < 0) = false := decide_eq_false_iff_not.mpr hnegF
        have h2 : decide (iw ≥ mo.buffers.length) = true := decide_eq_true_eq.mpr hge
        have : condB = true := by simp [condB, h1, h2]
        exact hbad this
    have hget : GlTF.getIdx? mo.buffers ix =
        some (mo.buffers[ix.toInt.toNat]'hltLen) :=
      getIdx?_eq_some_of_lt mo.buffers ix hnn hltLen
    have hiwlt : iw < mo.buffers.length := by omega
    have hilt : iw < mo.buffers.length := hiwlt
    let b : Buffer := mo.buffers[iw]'hilt
    have hbget : mo.buffers[ix.toInt.toNat]'hltLen = b := by
      congr 1; omega
    have hskip : ExS Gen.prog ⟨loc, m, ro⟩
        (.ite (.lor
          (.bin .lt (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 1) 16))
            (.const (.int IntTy.i32 0)))
          (.bin .ge (some IntTy.u32)
            (.cast IntTy.u32 (.load (.int IntTy.i32) (.field (.var 1) 16)))
            (.load (.int IntTy.u32) (.field (.var 0) 48))))
          (.ret (some (.const (.int IntTy.i32 1)))) .skip)
        .normal ⟨loc, m, ro⟩ :=
      ExS.ite (bc := false) hcondE htruth ExS.skip
    have hbase : EvE Gen.prog ⟨loc, m, ro⟩
        (.load .ptr (.field (.var 0) 40)) (.ptr bbase.b bbase.o) :=
      evLoadPtrQ loc m ro 0 mp mq mblk h0 hm 40 bbase (by omega) hbbase (hbptr (by omega))
    have hbd0 : m bbase.b = some bblk := hbufs.hm
    have hset2val : EvE Gen.prog ⟨loc, m, ro⟩
        (.index (.load .ptr (.field (.var 0) 40))
          (.load (.int IntTy.i32) (.field (.var 1) 16)) 128)
        (.ptr bbase.b (bbase.o + iw * 128)) := by
      have hval : IntTy.toInt IntTy.i32 (GlTF.wrap32 ix) = (iw : Int)
          := by
        rw [toInt_i32_wrap32']
        have : (ix.toInt.toNat : Int) = ix.toInt := Int.toNat_of_nonneg hnn
        rw [hiw]; exact this.symm
      have htmp := evIndexPtrSignedExpr loc m ro bbase.b bbase.o bblk
        (.load .ptr (.field (.var 0) 40))
        (.load (.int IntTy.i32) (.field (.var 1) 16))
        iw (GlTF.wrap32 ix) 128 hbase hbvLoad (t3_w32 ix) hval (by
          have := hbufs.hbnd iw hilt; omega) hbd0
      simpa using htmp
    let loc2 : Locals := loc.upd 2 (.ptr bbase.b (bbase.o + iw * 128))
    have hset2 : ExS Gen.prog ⟨loc, m, ro⟩
        (.set 2 (.index (.load .ptr (.field (.var 0) 40))
          (.load (.int IntTy.i32) (.field (.var 1) 16)) 128)) .normal
        ⟨loc2, m, ro⟩ :=
      ExS.set (v := .ptr bbase.b (bbase.o + iw * 128)) hset2val
    have hloc2_2 : loc2 2 = some (.ptr bbase.b (bbase.o + iw * 128)) := Locals.upd_same loc 2 _
    have hblLoad : EvE Gen.prog ⟨loc2, m, ro⟩
        (.load (.int IntTy.u64) (.field (.var 2) 16))
        (.int IntTy.u64 b.byteLength.toNat) :=
      evFieldU64 loc2 m ro 2 bbase.b (bbase.o + iw * 128) bblk hloc2_2 hbd0 16
        b.byteLength.toNat (by have := hbufs.hbnd iw hilt; omega)
        (u64_toNat_lt _) (by simpa [b] using hbufs.hbyte iw hilt)
    have hdcLoad : EvE Gen.prog ⟨loc2, m, ro⟩
        (.load (.int IntTy.u64) (.field (.field (.var 2) 24) 8))
        (.int IntTy.u64 b.dataCount.toNat) :=
      evField2Load loc2 m ro 2 bbase.b (bbase.o + iw * 128) bblk hloc2_2 hbd0 24 8
        IntTy.u64 8 b.dataCount.toNat rfl
        (by have := hbufs.hbnd iw hilt; omega)
        (u64_toNat_lt _) (by simpa [b, Nat.add_assoc] using hbufs.hdata iw hilt)
    let capNat : Nat := if b.byteLength.toNat != 0 then b.byteLength.toNat
      else b.dataCount.toNat
    have hcapE : EvE Gen.prog ⟨loc2, m, ro⟩
        (.cond (.load (.int IntTy.u64) (.field (.var 2) 16))
          (.load (.int IntTy.u64) (.field (.var 2) 16))
          (.load (.int IntTy.u64) (.field (.field (.var 2) 24) 8)))
        (.int IntTy.u64 capNat) := by
      by_cases hb0 : b.byteLength.toNat != 0
      · have htr : truthy (.int IntTy.u64 b.byteLength.toNat) = .ok true := by
          show Res.ok (b.byteLength.toNat != 0) = Res.ok true
          rw [hb0]
        have h := EvE.cond (bc := true)
          (a := (.load (.int IntTy.u64) (.field (.var 2) 16)))
          (b := (.load (.int IntTy.u64) (.field (.field (.var 2) 24) 8)))
          hblLoad htr hblLoad
        simpa [capNat, hb0] using h
      · have hf : (b.byteLength.toNat != 0) = false := Bool.eq_false_iff.mpr hb0
        have htr : truthy (.int IntTy.u64 b.byteLength.toNat) = .ok false := by
          show Res.ok (b.byteLength.toNat != 0) = Res.ok false
          rw [hf]
        have h := EvE.cond (bc := false)
          (a := (.load (.int IntTy.u64) (.field (.var 2) 16)))
          (b := (.load (.int IntTy.u64) (.field (.field (.var 2) 24) 8)))
          hblLoad htr hdcLoad
        simpa [capNat, hf] using h
    let loc23 : Locals := loc2.upd 3 (.int IntTy.u64 capNat)
    have hset3 : ExS Gen.prog ⟨loc2, m, ro⟩
        (.set 3 (.cond (.load (.int IntTy.u64) (.field (.var 2) 16))
          (.load (.int IntTy.u64) (.field (.var 2) 16))
          (.load (.int IntTy.u64) (.field (.field (.var 2) 24) 8)))) .normal
        ⟨loc23, m, ro⟩ :=
      ExS.set (v := .int IntTy.u64 capNat) hcapE
    have hloc23_1 : loc23 1 = some (.ptr bvbp bvq) := by
      show (loc2.upd 3 (.int IntTy.u64 capNat)) 1 = _
      rw [show (loc2.upd 3 (.int IntTy.u64 capNat)) 1 = loc2 1 from by simp [Locals.upd]]
      show (loc.upd 2 (.ptr bbase.b (bbase.o + iw * 128))) 1 = _
      rw [show (loc.upd 2 (.ptr bbase.b (bbase.o + iw * 128))) 1 = loc 1 from by simp [Locals.upd]]
      exact h1
    have hloc23_3 : loc23 3 = some (.int IntTy.u64 capNat) := Locals.upd_same loc2 3 _
    have hboLoad : EvE Gen.prog ⟨loc23, m, ro⟩
        (.load (.int IntTy.u64) (.field (.var 1) 24))
        (.int IntTy.u64 bv.byteOffset.toNat) :=
      evFieldU64 loc23 m ro 1 bvbp bvq bvblk hloc23_1 hbvblk 24
        bv.byteOffset.toNat (by omega) (u64_toNat_lt _) hbvo
    have hblLoad2 : EvE Gen.prog ⟨loc23, m, ro⟩
        (.load (.int IntTy.u64) (.field (.var 1) 32))
        (.int IntTy.u64 bv.byteLength.toNat) :=
      evFieldU64 loc23 m ro 1 bvbp bvq bvblk hloc23_1 hbvblk 32
        bv.byteLength.toNat (by omega) (u64_toNat_lt _) hbvl
    have hcapSel : EvE Gen.prog ⟨loc23, m, ro⟩ (.var 3)
        (.int IntTy.u64 capNat) :=
      EvE.var (p := Gen.prog) (s := ⟨loc23, m, ro⟩) (i := 3) hloc23_3
    have hcapLt : capNat < 18446744073709551616 := by
      dsimp [capNat]; split <;> exact u64_toNat_lt _
    have hcallE : EvE Gen.prog ⟨loc23, m, ro⟩
        (.call 20 [
          (.load (.int IntTy.u64) (.field (.var 1) 24)),
          (.load (.int IntTy.u64) (.field (.var 1) 32)),
          (.var 3)])
        (.int IntTy.i32
          (if Validate.fits bv.byteOffset.toNat bv.byteLength.toNat capNat
            then 1 else 0)) :=
      evCallRangeFits loc23 m ro _ _ _ bv.byteOffset.toNat bv.byteLength.toNat capNat
        (u64_toNat_lt _) (u64_toNat_lt _) hcapLt hboLoad hblLoad2 hcapSel
    have hretEx : ExS Gen.prog ⟨loc23, m, ro⟩
        (.ret (some (.call 20 [
          (.load (.int IntTy.u64) (.field (.var 1) 24)),
          (.load (.int IntTy.u64) (.field (.var 1) 32)),
          (.var 3)])))
        (.ret (some (.int IntTy.i32
          (if Validate.fits bv.byteOffset.toNat bv.byteLength.toNat capNat
            then 1 else 0)))) ⟨loc23, m, ro⟩ :=
      ExS.ret hcallE
    have htail := ExS.seq hset2 (ExS.seq hset3 hretEx)
    have hspecEq : Validate.bufferViewOk mo bv =
        Validate.fits bv.byteOffset.toNat bv.byteLength.toNat capNat := by
      unfold Validate.bufferViewOk
      rw [hget]
      have hgetb : mo.buffers[ix.toInt.toNat]'hltLen = b := hbget
      rw [hgetb]
      have hcapEq : capNat = Validate.bufSize b := by
        unfold capNat Validate.bufSize
        rw [u64_bne_lit b.byteLength 0 (by decide)]
        by_cases h : b.byteLength.toNat = 0 <;> simp [h]
      rw [hcapEq]
    have hspecNat : (if Validate.bufferViewOk mo bv then (1 : Nat) else 0) =
        (if Validate.fits bv.byteOffset.toNat bv.byteLength.toNat capNat then 1 else 0) := by
      rw [hspecEq]
    have hwhole := ExS.seq hskip htail
    rw [hspecNat]
    exact ⟨⟨loc23, m, ro⟩, hwhole, rfl⟩


theorem evCtChainStep_ro (loc : Locals) (m : Mem) (ro : Bool) (v : Nat) (hv : v < 4294967296)
    (h0 : loc 0 = some (.int IntTy.i32 v)) :
    ∀ (cs : List Nat), (∀ c ∈ cs, c < 4294967296) →
      ∀ (e : Expr) (b : Bool),
        EvE Gen.prog ⟨loc, m, ro⟩ e (boolVal b) →
        EvE Gen.prog ⟨loc, m, ro⟩ (cs.foldl (fun e c => .lor e (ctEqExpr c)) e)
          (boolVal (cs.foldl
            (fun b c => b || decide (IntTy.toInt IntTy.i32 v = IntTy.toInt IntTy.i32 c)) b)) := by
  intro cs
  induction cs with
  | nil => intro _ e b he; simpa using he
  | cons c rest ih =>
    intro hc e b he
    have hc' : c < 4294967296 := hc c (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x < 4294967296 := fun x hx => hc x (List.mem_cons_of_mem c hx)
    have heq : EvE Gen.prog ⟨loc, m, ro⟩ (ctEqExpr c)
        (boolVal (decide (IntTy.toInt IntTy.i32 v = IntTy.toInt IntTy.i32 c))) :=
      EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 0) h0) (EvE.const _)
        (evalBin_eq_i32_gen v c hv hc')
    have hlor : EvE Gen.prog ⟨loc, m, ro⟩ (.lor e (ctEqExpr c))
        (boolVal (b || decide (IntTy.toInt IntTy.i32 v = IntTy.toInt IntTy.i32 c))) := by
      cases b
      · simp only [Bool.false_or]
        exact EvE.lor_false he (truthy_boolVal false) heq (truthy_boolVal _)
      · simp only [Bool.true_or]
        exact EvE.lor_true he (truthy_boolVal true)
    simpa [List.foldl_cons] using ih hrest _ _ hlor

theorem ct_ok_for_accessor_correct_ro (loc : Locals) (m : Mem) (ro : Bool) (ct : Int32)
    (h0 : loc 0 = some (.int IntTy.i32 (GlTF.wrap32 ct))) :
    ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__ct_ok_for_accessor.body
      (.ret (some (.int IntTy.i32 (if Validate.validAccessorCT ct then 1 else 0))))
      ⟨loc, m, ro⟩ := by
  have hbody : Gen.tg3__ct_ok_for_accessor.body = .ret (some (.lor (.lor (.lor (.lor (.lor
      (ctEqExpr 5120) (ctEqExpr 5121)) (ctEqExpr 5122)) (ctEqExpr 5123)) (ctEqExpr 5125))
      (ctEqExpr 5126))) := rfl
  rw [hbody]
  have hinit : EvE Gen.prog ⟨loc, m, ro⟩ (ctEqExpr 5120)
      (boolVal (decide (IntTy.toInt IntTy.i32 (GlTF.wrap32 ct)
        = IntTy.toInt IntTy.i32 5120))) :=
    EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 0) h0) (EvE.const _)
      (evalBin_eq_i32_gen _ 5120 (w32 ct) (by decide))
  have h := evCtChainStep_ro loc m ro (GlTF.wrap32 ct) (w32 ct) h0 [5121, 5122, 5123, 5125, 5126]
    (by decide) (ctEqExpr 5120) _ hinit
  have hfold : [5121, 5122, 5123, 5125, 5126].foldl
      (fun b c => b || decide (IntTy.toInt IntTy.i32 (GlTF.wrap32 ct)
        = IntTy.toInt IntTy.i32 c))
      (decide (IntTy.toInt IntTy.i32 (GlTF.wrap32 ct) = IntTy.toInt IntTy.i32 5120))
      = Validate.validAccessorCT ct := by
    simp only [List.foldl]
    rw [decide_toInt_beq _ 5120 (w32 ct) (by decide),
      decide_toInt_beq _ 5121 (w32 ct) (by decide),
      decide_toInt_beq _ 5122 (w32 ct) (by decide),
      decide_toInt_beq _ 5123 (w32 ct) (by decide),
      decide_toInt_beq _ 5125 (w32 ct) (by decide),
      decide_toInt_beq _ 5126 (w32 ct) (by decide),
      nat_beq_wrap32 ct 5120 (by decide), nat_beq_wrap32 ct 5121 (by decide),
      nat_beq_wrap32 ct 5122 (by decide), nat_beq_wrap32 ct 5123 (by decide),
      nat_beq_wrap32 ct 5125 (by decide), nat_beq_wrap32 ct 5126 (by decide)]
    simp [Validate.validAccessorCT, CT.byte, CT.ubyte, CT.short, CT.ushort, CT.uint,
      CT.float]
  simp only [hfold] at h
  simpa [boolVal] using ExS.ret h

theorem ct_ok_for_sparse_index_correct_ro (loc : Locals) (m : Mem) (ro : Bool) (ct : Int32)
    (h0 : loc 0 = some (.int IntTy.i32 (GlTF.wrap32 ct))) :
    ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__ct_ok_for_sparse_index.body
      (.ret (some (.int IntTy.i32 (if Validate.validSparseIndexCT ct then 1 else 0))))
      ⟨loc, m, ro⟩ := by
  have hbody : Gen.tg3__ct_ok_for_sparse_index.body = .ret (some (.lor (.lor
      (ctEqExpr 5121) (ctEqExpr 5123)) (ctEqExpr 5125))) := rfl
  rw [hbody]
  have hinit : EvE Gen.prog ⟨loc, m, ro⟩ (ctEqExpr 5121)
      (boolVal (decide (IntTy.toInt IntTy.i32 (GlTF.wrap32 ct)
        = IntTy.toInt IntTy.i32 5121))) :=
    EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 0) h0) (EvE.const _)
      (evalBin_eq_i32_gen _ 5121 (w32 ct) (by decide))
  have h := evCtChainStep_ro loc m ro (GlTF.wrap32 ct) (w32 ct) h0 [5123, 5125]
    (by decide) (ctEqExpr 5121) _ hinit
  have hfold : [5123, 5125].foldl
      (fun b c => b || decide (IntTy.toInt IntTy.i32 (GlTF.wrap32 ct)
        = IntTy.toInt IntTy.i32 c))
      (decide (IntTy.toInt IntTy.i32 (GlTF.wrap32 ct) = IntTy.toInt IntTy.i32 5121))
      = Validate.validSparseIndexCT ct := by
    simp only [List.foldl]
    rw [decide_toInt_beq _ 5121 (w32 ct) (by decide),
      decide_toInt_beq _ 5123 (w32 ct) (by decide),
      decide_toInt_beq _ 5125 (w32 ct) (by decide),
      nat_beq_wrap32 ct 5121 (by decide), nat_beq_wrap32 ct 5123 (by decide),
      nat_beq_wrap32 ct 5125 (by decide)]
    simp [Validate.validSparseIndexCT, CT.ubyte, CT.ushort, CT.uint]
  simp only [hfold] at h
  simpa [boolVal] using ExS.ret h


theorem int32_toInt_lt (x : Int32) : x.toInt < 2147483648 := by
  have hx := w32 x
  rw [← toInt_i32_wrap32' x, toInt_i32_eq _ hx]
  split <;> omega

theorem int32_toInt_ge (x : Int32) : -2147483648 ≤ x.toInt := by
  have hx := w32 x
  rw [← toInt_i32_wrap32' x, toInt_i32_eq _ hx]
  split <;> omega

theorem evCallCtAccessor (loc : Locals) (m : Mem) (ro : Bool) (e : Expr) (ct : Int32)
    (h : EvE Gen.prog ⟨loc, m, ro⟩ e (.int IntTy.i32 (GlTF.wrap32 ct))) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.call 21 [e])
      (.int IntTy.i32 (if Validate.validAccessorCT ct then 1 else 0)) := by
  have hfl : frameLocals Gen.tg3__ct_ok_for_accessor.params
      [.int IntTy.i32 (GlTF.wrap32 ct)] 0
      = some (.int IntTy.i32 (GlTF.wrap32 ct)) := by rfl
  have hbody := ct_ok_for_accessor_correct_ro
    (loc := frameLocals Gen.tg3__ct_ok_for_accessor.params
      [.int IntTy.i32 (GlTF.wrap32 ct)])
    (m := m) (ro := true) ct hfl
  exact EvE.call (f := 21) (args := [e])
    (vs := [.int IntTy.i32 (GlTF.wrap32 ct)])
    (fn := Gen.tg3__ct_ok_for_accessor) (s' := _)
    (EvArgs.cons h EvArgs.nil) rfl rfl hbody

theorem evCallCtSparse (loc : Locals) (m : Mem) (ro : Bool) (e : Expr) (ct : Int32)
    (h : EvE Gen.prog ⟨loc, m, ro⟩ e (.int IntTy.i32 (GlTF.wrap32 ct))) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.call 22 [e])
      (.int IntTy.i32 (if Validate.validSparseIndexCT ct then 1 else 0)) := by
  have hfl : frameLocals Gen.tg3__ct_ok_for_sparse_index.params
      [.int IntTy.i32 (GlTF.wrap32 ct)] 0
      = some (.int IntTy.i32 (GlTF.wrap32 ct)) := by rfl
  have hbody := ct_ok_for_sparse_index_correct_ro
    (loc := frameLocals Gen.tg3__ct_ok_for_sparse_index.params
      [.int IntTy.i32 (GlTF.wrap32 ct)])
    (m := m) (ro := true) ct hfl
  exact EvE.call (f := 22) (args := [e])
    (vs := [.int IntTy.i32 (GlTF.wrap32 ct)])
    (fn := Gen.tg3__ct_ok_for_sparse_index) (s' := _)
    (EvArgs.cons h EvArgs.nil) rfl rfl hbody

theorem evCallComponentSizeExpr (loc : Locals) (m : Mem) (ro : Bool) (e : Expr) (ct : Int32)
    (h : EvE Gen.prog ⟨loc, m, ro⟩ e (.int IntTy.i32 (GlTF.wrap32 ct))) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.call 11 [e])
      (.int IntTy.i32 (GlTF.wrap32 (GlTF.componentSize ct))) := by
  have hfl : frameLocals Gen.tg3_component_size.params
      [.int IntTy.i32 (GlTF.wrap32 ct)] 0
      = some (.int IntTy.i32 (GlTF.wrap32 ct)) := by rfl
  have hbody := component_size_correct
    (loc := frameLocals Gen.tg3_component_size.params [.int IntTy.i32 (GlTF.wrap32 ct)])
    (m := m) (ro := true) (n := GlTF.wrap32 ct) hfl (w32 ct)
  have hval : GlTF.wrap32 (GlTF.componentSize (Int32.ofNat (GlTF.wrap32 ct))) =
      GlTF.wrap32 (GlTF.componentSize ct) := by rw [int32_ofNat_wrap32 ct]
  exact EvE.call (f := 11) (args := [e])
    (vs := [.int IntTy.i32 (GlTF.wrap32 ct)])
    (fn := Gen.tg3_component_size) (s' := _)
    (EvArgs.cons h EvArgs.nil) rfl rfl (by
      show ExS Gen.prog ⟨frameLocals Gen.tg3_component_size.params
        [.int IntTy.i32 (GlTF.wrap32 ct)], m, true⟩
        Gen.tg3_component_size.body
        (.ret (some (.int IntTy.i32 (GlTF.wrap32 (GlTF.componentSize ct))))) _
      rw [← hval]
      exact hbody)

theorem evCallNumComponentsExpr (loc : Locals) (m : Mem) (ro : Bool) (e : Expr) (ty : Int32)
    (h : EvE Gen.prog ⟨loc, m, ro⟩ e (.int IntTy.i32 (GlTF.wrap32 ty))) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.call 12 [e])
      (.int IntTy.i32 (GlTF.wrap32 (GlTF.numComponents ty))) := by
  have hfl : frameLocals Gen.tg3_num_components.params
      [.int IntTy.i32 (GlTF.wrap32 ty)] 0
      = some (.int IntTy.i32 (GlTF.wrap32 ty)) := by rfl
  have hbody := num_components_correct
    (loc := frameLocals Gen.tg3_num_components.params [.int IntTy.i32 (GlTF.wrap32 ty)])
    (m := m) (ro := true) (n := GlTF.wrap32 ty) hfl (w32 ty)
  have hval : GlTF.wrap32 (GlTF.numComponents (Int32.ofNat (GlTF.wrap32 ty))) =
      GlTF.wrap32 (GlTF.numComponents ty) := by rw [int32_ofNat_wrap32 ty]
  exact EvE.call (f := 12) (args := [e])
    (vs := [.int IntTy.i32 (GlTF.wrap32 ty)])
    (fn := Gen.tg3_num_components) (s' := _)
    (EvArgs.cons h EvArgs.nil) rfl rfl (by
      show ExS Gen.prog ⟨frameLocals Gen.tg3_num_components.params
        [.int IntTy.i32 (GlTF.wrap32 ty)], m, true⟩
        Gen.tg3_num_components.body
        (.ret (some (.int IntTy.i32 (GlTF.wrap32 (GlTF.numComponents ty))))) _
      rw [← hval]
      exact hbody)

theorem exsCallComponentSizeDst (loc : Locals) (m : Mem) (ro : Bool) (d i : Nat) (e : Expr)
    (ct : Int32)
    (h : EvE Gen.prog ⟨loc, m, ro⟩ e (.int IntTy.i32 (GlTF.wrap32 ct))) :
    ExS Gen.prog ⟨loc, m, ro⟩ (.call (some d) 11 [e]) .normal
      ⟨loc.upd d (.int IntTy.i32 (GlTF.wrap32 (GlTF.componentSize ct))), m, ro⟩ := by
  have hfl : frameLocals Gen.tg3_component_size.params
      [.int IntTy.i32 (GlTF.wrap32 ct)] 0
      = some (.int IntTy.i32 (GlTF.wrap32 ct)) := by rfl
  have hbody := component_size_correct
    (loc := frameLocals Gen.tg3_component_size.params [.int IntTy.i32 (GlTF.wrap32 ct)])
    (m := m) (ro := ro) (n := GlTF.wrap32 ct) hfl (w32 ct)
  have hval : GlTF.wrap32 (GlTF.componentSize (Int32.ofNat (GlTF.wrap32 ct))) =
      GlTF.wrap32 (GlTF.componentSize ct) := by rw [int32_ofNat_wrap32 ct]
  exact ExS.call_dst (d := d) (f := 11) (fn := Gen.tg3_component_size)
    (args := [e]) (vs := [.int IntTy.i32 (GlTF.wrap32 ct)])
    (EvArgs.cons h EvArgs.nil) rfl rfl (by
      show ExS Gen.prog ⟨frameLocals Gen.tg3_component_size.params
        [.int IntTy.i32 (GlTF.wrap32 ct)], m, ro⟩
        Gen.tg3_component_size.body
        (.ret (some (.int IntTy.i32 (GlTF.wrap32 (GlTF.componentSize ct))))) _
      rw [← hval]
      exact hbody)

theorem exsCallNumComponentsDst (loc : Locals) (m : Mem) (ro : Bool) (d i : Nat) (e : Expr)
    (ty : Int32)
    (h : EvE Gen.prog ⟨loc, m, ro⟩ e (.int IntTy.i32 (GlTF.wrap32 ty))) :
    ExS Gen.prog ⟨loc, m, ro⟩ (.call (some d) 12 [e]) .normal
      ⟨loc.upd d (.int IntTy.i32 (GlTF.wrap32 (GlTF.numComponents ty))), m, ro⟩ := by
  have hfl : frameLocals Gen.tg3_num_components.params
      [.int IntTy.i32 (GlTF.wrap32 ty)] 0
      = some (.int IntTy.i32 (GlTF.wrap32 ty)) := by rfl
  have hbody := num_components_correct
    (loc := frameLocals Gen.tg3_num_components.params [.int IntTy.i32 (GlTF.wrap32 ty)])
    (m := m) (ro := ro) (n := GlTF.wrap32 ty) hfl (w32 ty)
  have hval : GlTF.wrap32 (GlTF.numComponents (Int32.ofNat (GlTF.wrap32 ty))) =
      GlTF.wrap32 (GlTF.numComponents ty) := by rw [int32_ofNat_wrap32 ty]
  exact ExS.call_dst (d := d) (f := 12) (fn := Gen.tg3_num_components)
    (args := [e]) (vs := [.int IntTy.i32 (GlTF.wrap32 ty)])
    (EvArgs.cons h EvArgs.nil) rfl rfl (by
      show ExS Gen.prog ⟨frameLocals Gen.tg3_num_components.params
        [.int IntTy.i32 (GlTF.wrap32 ty)], m, ro⟩
        Gen.tg3_num_components.body
        (.ret (some (.int IntTy.i32 (GlTF.wrap32 (GlTF.numComponents ty))))) _
      rw [← hval]
      exact hbody)

structure BVArrayAt (m : Mem) (base : Loc) (blk : Block) (bvs : List BufferView) : Prop where
  hm : m base.b = some blk
  hbnd : ∀ i (hi : i < bvs.length), base.o + i * 128 + 44 ≤ blk.length
  hbuf : ∀ i (hi : i < bvs.length),
    List.take 4 (List.drop (base.o + i * 128 + 16) blk) = encodeLE 4 (GlTF.wrap32 bvs[i].buffer)
  hoff : ∀ i (hi : i < bvs.length),
    List.take 8 (List.drop (base.o + i * 128 + 24) blk) = encodeLE 8 bvs[i].byteOffset.toNat
  hlen : ∀ i (hi : i < bvs.length),
    List.take 8 (List.drop (base.o + i * 128 + 32) blk) = encodeLE 8 bvs[i].byteLength.toNat
  hstride : ∀ i (hi : i < bvs.length),
    List.take 4 (List.drop (base.o + i * 128 + 40) blk) = encodeLE 4 bvs[i].byteStride.toNat


def i32ToU64 (x : Int32) : Nat := IntTy.wrap IntTy.u64 x.toInt

def sparseCountSpec (sc : Int32) (count : Nat) : Bool :=
  !(decide (sc.toInt < 0) || decide (i32ToU64 sc > count))

theorem evalCast_i32_u64_val (v : Nat) :
    evalCast IntTy.u64 (.int IntTy.i32 v)
      = .ok (.int IntTy.u64 (IntTy.wrap IntTy.u64 (IntTy.toInt IntTy.i32 v))) := by
  simp [evalCast, IntTy.u64, IntTy.i32]

theorem i32ToU64_lt (x : Int32) : i32ToU64 x < 18446744073709551616 := by
  have := wrap_lt IntTy.u64 x.toInt
  simpa [i32ToU64, IntTy.u64, IntTy.modulus] using this

theorem sparse_count_ok_correct (loc : Locals) (m : Mem) (ro : Bool)
    (sc : Int32) (count : Nat)
    (h0 : loc 0 = some (.int IntTy.i32 (GlTF.wrap32 sc)))
    (h1 : loc 1 = some (.int IntTy.u64 count))
    (hcount : count < 18446744073709551616) :
    ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__sparse_count_ok.body
      (.ret (some (.int IntTy.i32 (if sparseCountSpec sc count then 1 else 0))))
      ⟨loc, m, ro⟩ := by
  have hbody : Gen.tg3__sparse_count_ok.body =
    (.seq
      (.ite (.lor
        (.bin .lt (some IntTy.i32) (.var 0) (.const (.int IntTy.i32 0)))
        (.bin .gt (some IntTy.u64) (.cast IntTy.u64 (.var 0)) (.var 1)))
        (.ret (some (.const (.int IntTy.i32 0)))) .skip)
      (.ret (some (.const (.int IntTy.i32 1))))) := rfl
  rw [hbody]
  let bad : Bool := decide (sc.toInt < 0) || decide (i32ToU64 sc > count)
  have hlt : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .lt (some IntTy.i32) (.var 0) (.const (.int IntTy.i32 0)))
      (boolVal (decide (sc.toInt < 0))) := by
    have h := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 0) h0)
      (EvE.const _) (evalBin_lt_i32_zero (GlTF.wrap32 sc) (t3_w32 sc))
    simpa [toInt_i32_wrap32'] using h
  have hcastE : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.var 0)) (.int IntTy.u64 (i32ToU64 sc)) := by
    refine EvE.cast (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 0) h0) ?_
    rw [evalCast_i32_u64_val, toInt_i32_wrap32']
    simp [i32ToU64]
  have hgt : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .gt (some IntTy.u64) (.cast IntTy.u64 (.var 0)) (.var 1))
      (boolVal (decide (i32ToU64 sc > count))) :=
    EvE.bin hcastE (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 1) h1)
      (evalBin_gt_u64_gen (i32ToU64 sc) count (i32ToU64_lt sc) hcount)
  have hcond : EvE Gen.prog ⟨loc, m, ro⟩
      (.lor
        (.bin .lt (some IntTy.i32) (.var 0) (.const (.int IntTy.i32 0)))
        (.bin .gt (some IntTy.u64) (.cast IntTy.u64 (.var 0)) (.var 1)))
      (boolVal bad) := by
    have h := EvE.lor_bool hlt hgt
    simpa [bad] using h
  by_cases hb : bad = true
  · have htruth : truthy (boolVal bad) = .ok true := by
      rw [truthy_boolVal]; exact congrArg Res.ok hb
    have hspec : sparseCountSpec sc count = false := by
      unfold sparseCountSpec
      change (!bad) = false
      rw [hb]; rfl
    have hspecNat : (if sparseCountSpec sc count then (1 : Nat) else 0) = 0 := by
      simp [hspec]
    have hite : ExS Gen.prog ⟨loc, m, ro⟩
        (.ite (.lor
          (.bin .lt (some IntTy.i32) (.var 0) (.const (.int IntTy.i32 0)))
          (.bin .gt (some IntTy.u64) (.cast IntTy.u64 (.var 0)) (.var 1)))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        (.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ :=
      ExS.ite (bc := true) hcond htruth (ExS.ret (EvE.const _))
    rw [hspecNat]
    have hret := ExS.seq_ret (b := .ret (some (.const (.int IntTy.i32 1)))) hite
    simpa using hret
  · have hbf : bad = false := Bool.eq_false_iff.mpr hb
    have htruth : truthy (boolVal bad) = .ok false := by
      rw [truthy_boolVal]; exact congrArg Res.ok hbf
    have hspec : sparseCountSpec sc count = true := by
      unfold sparseCountSpec
      change (!bad) = true
      rw [hbf]; rfl
    have hspecNat : (if sparseCountSpec sc count then (1 : Nat) else 0) = 1 := by
      simp [hspec]
    have hite : ExS Gen.prog ⟨loc, m, ro⟩
        (.ite (.lor
          (.bin .lt (some IntTy.i32) (.var 0) (.const (.int IntTy.i32 0)))
          (.bin .gt (some IntTy.u64) (.cast IntTy.u64 (.var 0)) (.var 1)))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        .normal ⟨loc, m, ro⟩ :=
      ExS.ite (bc := false) hcond htruth ExS.skip
    rw [hspecNat]
    have hret := ExS.seq hite (ExS.ret (EvE.const (.int IntTy.i32 1)))
    simpa using hret


theorem mul_lt_u64_of_le_div {n elem : Nat} (hn : n ≠ 0)
    (h : ¬ elem > 18446744073709551615 / n) :
    n * elem < 18446744073709551616 := by
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have hle : elem ≤ 18446744073709551615 / n := by omega
  have hm : elem * n ≤ 18446744073709551615 := (Nat.le_div_iff_mul_le hpos).mp hle
  rw [Nat.mul_comm] at hm
  omega

theorem ge_u64_of_div_gt {n elem : Nat} (hn : n ≠ 0)
    (h : elem > 18446744073709551615 / n) :
    18446744073709551616 ≤ n * elem := by
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have hnot : ¬ elem * n ≤ 18446744073709551615 := by
    intro hm
    have : elem ≤ 18446744073709551615 / n := (Nat.le_div_iff_mul_le hpos).mpr hm
    omega
  have hmul : elem * n > 18446744073709551615 := by omega
  rw [Nat.mul_comm] at hmul
  omega

def sparseValuesSpec (n elem off len : Nat) : Bool :=
  decide (n * elem < 18446744073709551616) && Validate.fits off (n * elem) len

theorem sparse_values_ok_correct (loc : Locals) (m : Mem) (ro : Bool)
    (n elem off len : Nat)
    (h0 : loc 0 = some (.int IntTy.u64 n))
    (h1 : loc 1 = some (.int IntTy.u64 elem))
    (h2 : loc 2 = some (.int IntTy.u64 off))
    (h3 : loc 3 = some (.int IntTy.u64 len))
    (hn : n < 18446744073709551616) (helem : elem < 18446744073709551616)
    (hoff : off < 18446744073709551616) (hlen : len < 18446744073709551616) :
    ∃ s', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__sparse_values_ok.body
      (.ret (some (.int IntTy.i32 (if sparseValuesSpec n elem off len then 1 else 0)))) s' ∧
      s'.mem = m := by
  have hbody : Gen.tg3__sparse_values_ok.body =
    (.seq
      (.set 4 (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
      (.seq
        (.ite (.land
          (.bin .ne (some IntTy.u64) (.var 0)
            (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
          (.bin .gt (some IntTy.u64) (.var 1)
            (.bin .div (some IntTy.u64)
              (.const (.int IntTy.u64 18446744073709551615)) (.var 0))))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        (.seq
          (.set 4 (.bin .mul (some IntTy.u64) (.var 0) (.var 1)))
          (.ret (some (.call 20 [(.var 2), (.var 4), (.var 3)])))))) := rfl
  rw [hbody]
  have hset0 : ExS Gen.prog ⟨loc, m, ro⟩
      (.set 4 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal
      ⟨loc.upd 4 (.int IntTy.u64 0), m, ro⟩ :=
    ExS.set (i := 4) (EvE.cast (EvE.const _) evalCast_u64_i32_zero)
  let l4 : Locals := loc.upd 4 (.int IntTy.u64 0)
  have hl4_0 : l4 0 = some (.int IntTy.u64 n) := by
    show (loc.upd 4 _) 0 = _; rw [show (loc.upd 4 _) 0 = loc 0 from by simp [Locals.upd]]; exact h0
  have hl4_1 : l4 1 = some (.int IntTy.u64 elem) := by
    show (loc.upd 4 _) 1 = _; rw [show (loc.upd 4 _) 1 = loc 1 from by simp [Locals.upd]]; exact h1
  have hcast0 : EvE Gen.prog ⟨l4, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
    EvE.cast (EvE.const _) evalCast_u64_i32_zero
  have hne : EvE Gen.prog ⟨l4, m, ro⟩
      (.bin .ne (some IntTy.u64) (.var 0)
        (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
      (boolVal (decide (n ≠ 0))) := by
    have h := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨l4, m, ro⟩) (i := 0) hl4_0)
      hcast0 (evalBin_ne_u64_gen n 0 hn (by decide))
    simpa using h
  have hcond : EvE Gen.prog ⟨l4, m, ro⟩
      (.land
        (.bin .ne (some IntTy.u64) (.var 0)
          (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
        (.bin .gt (some IntTy.u64) (.var 1)
          (.bin .div (some IntTy.u64)
            (.const (.int IntTy.u64 18446744073709551615)) (.var 0))))
      (boolVal (decide (n ≠ 0) && decide (elem > 18446744073709551615 / n))) := by
    by_cases hn0 : n = 0
    · have hneF : decide (n ≠ 0) = false := by
        have : ¬ n ≠ 0 := by omega
        exact decide_eq_false_iff_not.mpr this
      have h := EvE.land_false (p := Gen.prog) (s := ⟨l4, m, ro⟩)
        (b := (.bin .gt (some IntTy.u64) (.var 1)
          (.bin .div (some IntTy.u64)
            (.const (.int IntTy.u64 18446744073709551615)) (.var 0))))
        hne (by rw [truthy_boolVal]; exact congrArg Res.ok hneF)
      simpa [hneF] using h
    · have hneT : decide (n ≠ 0) = true := decide_eq_true_eq.mpr hn0
      have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hdiv : EvE Gen.prog ⟨l4, m, ro⟩
          (.bin .div (some IntTy.u64)
            (.const (.int IntTy.u64 18446744073709551615)) (.var 0))
          (.int IntTy.u64 (18446744073709551615 / n)) :=
        EvE.bin (EvE.const _)
          (EvE.var (p := Gen.prog) (s := ⟨l4, m, ro⟩) (i := 0) hl4_0)
          (by
            simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
              Nat.mod_eq_of_lt (show (18446744073709551615 : Nat) < 18446744073709551616 by decide),
              Nat.mod_eq_of_lt hn, hn0])
      have hgt : EvE Gen.prog ⟨l4, m, ro⟩
          (.bin .gt (some IntTy.u64) (.var 1)
            (.bin .div (some IntTy.u64)
              (.const (.int IntTy.u64 18446744073709551615)) (.var 0)))
          (boolVal (decide (elem > 18446744073709551615 / n))) :=
        EvE.bin (EvE.var (p := Gen.prog) (s := ⟨l4, m, ro⟩) (i := 1) hl4_1) hdiv
          (evalBin_gt_u64_gen elem _ helem
            (by have hdivle : 18446744073709551615 / n ≤ 18446744073709551615 :=
                  Nat.div_le_self 18446744073709551615 n
                omega))
      have h := EvE.land_true (p := Gen.prog) (s := ⟨l4, m, ro⟩)
        (a := (.bin .ne (some IntTy.u64) (.var 0)
          (.cast IntTy.u64 (.const (.int IntTy.i32 0)))))
        (b := (.bin .gt (some IntTy.u64) (.var 1)
          (.bin .div (some IntTy.u64)
            (.const (.int IntTy.u64 18446744073709551615)) (.var 0))))
        hne (by rw [truthy_boolVal]; exact congrArg Res.ok hneT) hgt
        (truthy_boolVal (decide (elem > 18446744073709551615 / n)))
      simpa [hneT] using h
  by_cases hbad : decide (n ≠ 0) && decide (elem > 18446744073709551615 / n) = true
  · have htruth : truthy (boolVal (decide (n ≠ 0) && decide (elem > 18446744073709551615 / n))) = .ok true := by
      rw [truthy_boolVal]; exact congrArg Res.ok hbad
    have hspecFalse : sparseValuesSpec n elem off len = false := by
      unfold sparseValuesSpec
      have h1 : n ≠ 0 := by
        by_cases h : n = 0
        · simp [h] at hbad
        · exact h
      have h2 : elem > 18446744073709551615 / n := by
        by_cases h : elem > 18446744073709551615 / n
        · exact h
        · simp [h] at hbad
      have hge := ge_u64_of_div_gt h1 h2
      have hnot : ¬ n * elem < 18446744073709551616 := by omega
      simp [hnot]
    have hite : ExS Gen.prog ⟨l4, m, ro⟩
        (.ite (.land
          (.bin .ne (some IntTy.u64) (.var 0)
            (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
          (.bin .gt (some IntTy.u64) (.var 1)
            (.bin .div (some IntTy.u64)
              (.const (.int IntTy.u64 18446744073709551615)) (.var 0))))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        (.ret (some (.int IntTy.i32 0))) ⟨l4, m, ro⟩ :=
      ExS.ite (bc := true) hcond htruth (ExS.ret (EvE.const _))
    have hspecNat : (if sparseValuesSpec n elem off len then (1 : Nat) else 0) = 0 := by
      simp [hspecFalse]
    rw [hspecNat]
    have hseq := ExS.seq hset0 (ExS.seq_ret (b := .seq
      (.set 4 (.bin .mul (some IntTy.u64) (.var 0) (.var 1)))
      (.ret (some (.call 20 [(.var 2), (.var 4), (.var 3)])))) hite)
    exact ⟨⟨l4, m, ro⟩, hseq, rfl⟩
  · have hbadF : (decide (n ≠ 0) && decide (elem > 18446744073709551615 / n)) = false :=
      Bool.eq_false_iff.mpr hbad
    have htruth : truthy (boolVal (decide (n ≠ 0) && decide (elem > 18446744073709551615 / n))) = .ok false := by
      rw [truthy_boolVal]; exact congrArg Res.ok hbadF
    have hskip : ExS Gen.prog ⟨l4, m, ro⟩
        (.ite (.land
          (.bin .ne (some IntTy.u64) (.var 0)
            (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
          (.bin .gt (some IntTy.u64) (.var 1)
            (.bin .div (some IntTy.u64)
              (.const (.int IntTy.u64 18446744073709551615)) (.var 0))))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        .normal ⟨l4, m, ro⟩ :=
      ExS.ite (bc := false) hcond htruth ExS.skip
    have hnotbad : ¬ (decide (n ≠ 0) && decide (elem > 18446744073709551615 / n)) = true := hbad
    have hmulLt : n * elem < 18446744073709551616 := by
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hle : ¬ elem > 18446744073709551615 / n := by
          intro hgt
          apply hnotbad
          have hneT : decide (n ≠ 0) = true := decide_eq_true_eq.mpr hn0
          have hgtT : decide (elem > 18446744073709551615 / n) = true := decide_eq_true_eq.mpr hgt
          simp [hneT, hgtT]
        exact mul_lt_u64_of_le_div hn0 hle
    have hmulE : EvE Gen.prog ⟨l4, m, ro⟩
        (.bin .mul (some IntTy.u64) (.var 0) (.var 1))
        (.int IntTy.u64 (n * elem)) :=
      evMulU64 l4 m ro n elem (.var 0) (.var 1)
        (EvE.var (p := Gen.prog) (s := ⟨l4, m, ro⟩) (i := 0) hl4_0)
        (EvE.var (p := Gen.prog) (s := ⟨l4, m, ro⟩) (i := 1) hl4_1) hmulLt
    let l4b : Locals := l4.upd 4 (.int IntTy.u64 (n * elem))
    have hset4b : ExS Gen.prog ⟨l4, m, ro⟩
        (.set 4 (.bin .mul (some IntTy.u64) (.var 0) (.var 1))) .normal
        ⟨l4b, m, ro⟩ :=
      ExS.set (v := .int IntTy.u64 (n * elem)) hmulE
    have hl4b_2 : l4b 2 = some (.int IntTy.u64 off) := by
      show (l4.upd 4 _) 2 = _; rw [show (l4.upd 4 _) 2 = l4 2 from by simp [Locals.upd]]
      show (loc.upd 4 _) 2 = _; rw [show (loc.upd 4 _) 2 = loc 2 from by simp [Locals.upd]]; exact h2
    have hl4b_3 : l4b 3 = some (.int IntTy.u64 len) := by
      show (l4.upd 4 _) 3 = _; rw [show (l4.upd 4 _) 3 = l4 3 from by simp [Locals.upd]]
      show (loc.upd 4 _) 3 = _; rw [show (loc.upd 4 _) 3 = loc 3 from by simp [Locals.upd]]; exact h3
    have hl4b_4 : l4b 4 = some (.int IntTy.u64 (n * elem)) := Locals.upd_same l4 4 _
    have hcall : EvE Gen.prog ⟨l4b, m, ro⟩
        (.call 20 [(.var 2), (.var 4), (.var 3)])
        (.int IntTy.i32 (if Validate.fits off (n * elem) len then 1 else 0)) :=
      evCallRangeFits l4b m ro (.var 2) (.var 4) (.var 3) off (n * elem) len
        hoff (by omega) hlen
        (EvE.var (p := Gen.prog) (s := ⟨l4b, m, ro⟩) (i := 2) hl4b_2)
        (EvE.var (p := Gen.prog) (s := ⟨l4b, m, ro⟩) (i := 4) hl4b_4)
        (EvE.var (p := Gen.prog) (s := ⟨l4b, m, ro⟩) (i := 3) hl4b_3)
    have hret := ExS.ret hcall
    have htail := ExS.seq hset4b hret
    have hspecTrue : sparseValuesSpec n elem off len =
        Validate.fits off (n * elem) len := by
      unfold sparseValuesSpec
      simp [hmulLt]
    have hspecNat : (if sparseValuesSpec n elem off len then (1 : Nat) else 0) =
        (if Validate.fits off (n * elem) len then 1 else 0) := by rw [hspecTrue]
    rw [hspecNat]
    have hwhole := ExS.seq hset0 (ExS.seq hskip htail)
    exact ⟨⟨l4b, m, ro⟩, hwhole, rfl⟩


theorem evalBin_le_i32_toInt (a c : Nat) (ha : a < 4294967296) (hc : c < 4294967296) :
    evalBin .le (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 c)
      = .ok (boolVal (IntTy.toInt IntTy.i32 a ≤ IntTy.toInt IntTy.i32 c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem i32ToU64_eq_toNat (x : Int32) (h : 0 ≤ x.toInt) : i32ToU64 x = x.toInt.toNat := by
  have hlt : x.toInt < (2 ^ 64 : Nat) := by
    have := int32_toInt_lt x
    omega
  unfold i32ToU64 IntTy.wrap IntTy.modulus
  rw [Int.emod_eq_of_lt h (by exact_mod_cast hlt)]

def sparseIndicesSpec (n : Nat) (isz : Int32) (off len : Nat) : Bool :=
  decide (0 < isz) && decide (n * isz.toInt.toNat < 18446744073709551616) &&
    Validate.fits off (n * isz.toInt.toNat) len

theorem sparse_indices_ok_correct (loc : Locals) (m : Mem) (ro : Bool)
    (n off len : Nat) (isz : Int32)
    (h0 : loc 0 = some (.int IntTy.u64 n))
    (h1 : loc 1 = some (.int IntTy.i32 (GlTF.wrap32 isz)))
    (h2 : loc 2 = some (.int IntTy.u64 off))
    (h3 : loc 3 = some (.int IntTy.u64 len))
    (hn : n < 18446744073709551616) (hoff : off < 18446744073709551616)
    (hlen : len < 18446744073709551616) :
    ∃ s', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__sparse_indices_ok.body
      (.ret (some (.int IntTy.i32
        (if sparseIndicesSpec n isz off len then 1 else 0)))) s' ∧ s'.mem = m := by
  have hbody : Gen.tg3__sparse_indices_ok.body =
    (.seq
      (.set 4 (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
      (.seq
        (.ite (.bin .le (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 0)))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        (.seq
          (.ite (.land
            (.bin .ne (some IntTy.u64) (.var 0)
              (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
            (.bin .gt (some IntTy.u64) (.cast IntTy.u64 (.var 1))
              (.bin .div (some IntTy.u64)
                (.const (.int IntTy.u64 18446744073709551615)) (.var 0))))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          (.seq
            (.set 4 (.bin .mul (some IntTy.u64) (.var 0) (.cast IntTy.u64 (.var 1))))
            (.ret (some (.call 20 [(.var 2), (.var 4), (.var 3)]))))))) := rfl
  rw [hbody]
  let tailAfterBad : Stmt :=
    (.seq
      (.set 4 (.bin .mul (some IntTy.u64) (.var 0) (.cast IntTy.u64 (.var 1))))
      (.ret (some (.call 20 [(.var 2), (.var 4), (.var 3)]))))
  let restStmt : Stmt :=
    (.seq
      (.ite (.land
        (.bin .ne (some IntTy.u64) (.var 0)
          (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
        (.bin .gt (some IntTy.u64) (.cast IntTy.u64 (.var 1))
          (.bin .div (some IntTy.u64)
            (.const (.int IntTy.u64 18446744073709551615)) (.var 0))))
        (.ret (some (.const (.int IntTy.i32 0)))) .skip)
      tailAfterBad)
  have hset0 : ExS Gen.prog ⟨loc, m, ro⟩
      (.set 4 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal
      ⟨loc.upd 4 (.int IntTy.u64 0), m, ro⟩ :=
    ExS.set (i := 4) (EvE.cast (EvE.const _) evalCast_u64_i32_zero)
  let l4 : Locals := loc.upd 4 (.int IntTy.u64 0)
  have hl4_0 : l4 0 = some (.int IntTy.u64 n) := by
    show (loc.upd 4 _) 0 = _; rw [show (loc.upd 4 _) 0 = loc 0 from by simp [Locals.upd]]; exact h0
  have hl4_1 : l4 1 = some (.int IntTy.i32 (GlTF.wrap32 isz)) := by
    show (loc.upd 4 _) 1 = _; rw [show (loc.upd 4 _) 1 = loc 1 from by simp [Locals.upd]]; exact h1
  have hle : EvE Gen.prog ⟨l4, m, ro⟩
      (.bin .le (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 0)))
      (boolVal (decide (isz.toInt ≤ 0))) := by
    have h := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨l4, m, ro⟩) (i := 1) hl4_1)
      (EvE.const _) (evalBin_le_i32_toInt (GlTF.wrap32 isz) 0 (t3_w32 isz) (by decide))
    simpa [toInt_i32_wrap32', toInt_i32_zero] using h
  by_cases hle0 : isz.toInt ≤ 0
  · have htruth : truthy (boolVal (decide (isz.toInt ≤ 0))) = .ok true := by
      rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_true_eq.mpr hle0)
    have hspecFalse : sparseIndicesSpec n isz off len = false := by
      unfold sparseIndicesSpec
      have hnotpos : ¬ (0 : Int32) < isz := by
        rw [int32_lt_iff_toInt]
        have hz : (0 : Int32).toInt = 0 := by decide
        rw [hz]; omega
      have hdec : decide (0 < isz) = false := decide_eq_false_iff_not.mpr hnotpos
      simp [hdec]
    have hite : ExS Gen.prog ⟨l4, m, ro⟩
        (.ite (.bin .le (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 0)))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        (.ret (some (.int IntTy.i32 0))) ⟨l4, m, ro⟩ :=
      ExS.ite (bc := true) hle htruth (ExS.ret (EvE.const _))
    have hspecNat : (if sparseIndicesSpec n isz off len then (1 : Nat) else 0) = 0 := by
      simp [hspecFalse]
    rw [hspecNat]
    have hseq := ExS.seq hset0 (ExS.seq_ret (b := restStmt) hite)
    refine ⟨⟨l4, m, ro⟩, ?_, rfl⟩
    simpa [restStmt] using hseq
  · have hleF : decide (isz.toInt ≤ 0) = false := decide_eq_false_iff_not.mpr hle0
    have htruth : truthy (boolVal (decide (isz.toInt ≤ 0))) = .ok false := by
      rw [truthy_boolVal]; exact congrArg Res.ok hleF
    have hskip0 : ExS Gen.prog ⟨l4, m, ro⟩
        (.ite (.bin .le (some IntTy.i32) (.var 1) (.const (.int IntTy.i32 0)))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        .normal ⟨l4, m, ro⟩ :=
      ExS.ite (bc := false) hle htruth ExS.skip
    have hposInt : 0 < isz.toInt := by omega
    have hiszPos : (0 : Int32) < isz := (int32_lt_iff_toInt 0 isz).mpr (by
      have hz : (0 : Int32).toInt = 0 := by decide
      rwa [hz])
    have hiszNat : isz.toInt.toNat = GlTF.wrap32 isz := int32_pos_toInt_toNat isz hiszPos
    have hi32u64 : i32ToU64 isz = isz.toInt.toNat := i32ToU64_eq_toNat isz (by omega)
    have hcast0 : EvE Gen.prog ⟨l4, m, ro⟩
        (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
      EvE.cast (EvE.const _) evalCast_u64_i32_zero
    have hne : EvE Gen.prog ⟨l4, m, ro⟩
        (.bin .ne (some IntTy.u64) (.var 0)
          (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
        (boolVal (decide (n ≠ 0))) := by
      have h := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨l4, m, ro⟩) (i := 0) hl4_0)
        hcast0 (evalBin_ne_u64_gen n 0 hn (by decide))
      simpa using h
    have hcastIsz : EvE Gen.prog ⟨l4, m, ro⟩
        (.cast IntTy.u64 (.var 1)) (.int IntTy.u64 isz.toInt.toNat) := by
      refine EvE.cast (EvE.var (p := Gen.prog) (s := ⟨l4, m, ro⟩) (i := 1) hl4_1) ?_
      rw [evalCast_i32_u64_val, toInt_i32_wrap32']
      have heq : IntTy.wrap IntTy.u64 isz.toInt = isz.toInt.toNat := by
        rw [← i32ToU64_eq_toNat isz (by omega)]; rfl
      simp [heq]
    let iszN : Nat := isz.toInt.toNat
    let bad : Bool := decide (n ≠ 0) && decide (iszN > 18446744073709551615 / n)
    have hcond : EvE Gen.prog ⟨l4, m, ro⟩
        (.land
          (.bin .ne (some IntTy.u64) (.var 0)
            (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
          (.bin .gt (some IntTy.u64) (.cast IntTy.u64 (.var 1))
            (.bin .div (some IntTy.u64)
              (.const (.int IntTy.u64 18446744073709551615)) (.var 0))))
        (boolVal bad) := by
      by_cases hn0 : n = 0
      · have hneF : decide (n ≠ 0) = false := by
          have : ¬ n ≠ 0 := by omega
          exact decide_eq_false_iff_not.mpr this
        have h := EvE.land_false (p := Gen.prog) (s := ⟨l4, m, ro⟩)
          (b := (.bin .gt (some IntTy.u64) (.cast IntTy.u64 (.var 1))
            (.bin .div (some IntTy.u64)
              (.const (.int IntTy.u64 18446744073709551615)) (.var 0))))
          hne (by rw [truthy_boolVal]; exact congrArg Res.ok hneF)
        simpa [bad, hneF] using h
      · have hneT : decide (n ≠ 0) = true := decide_eq_true_eq.mpr hn0
        have hdiv : EvE Gen.prog ⟨l4, m, ro⟩
            (.bin .div (some IntTy.u64)
              (.const (.int IntTy.u64 18446744073709551615)) (.var 0))
            (.int IntTy.u64 (18446744073709551615 / n)) :=
          EvE.bin (EvE.const _)
            (EvE.var (p := Gen.prog) (s := ⟨l4, m, ro⟩) (i := 0) hl4_0)
            (by
              simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
                Nat.mod_eq_of_lt (show (18446744073709551615 : Nat) < 18446744073709551616 by decide),
                Nat.mod_eq_of_lt hn, hn0])
        have hiszLt : isz.toInt.toNat < 18446744073709551616 := by
          have := int32_toInt_lt isz
          omega
        have hgt : EvE Gen.prog ⟨l4, m, ro⟩
            (.bin .gt (some IntTy.u64) (.cast IntTy.u64 (.var 1))
              (.bin .div (some IntTy.u64)
                (.const (.int IntTy.u64 18446744073709551615)) (.var 0)))
            (boolVal (decide (iszN > 18446744073709551615 / n))) :=
          EvE.bin hcastIsz hdiv
            (evalBin_gt_u64_gen iszN _ hiszLt
              (by have hdivle : 18446744073709551615 / n ≤ 18446744073709551615 :=
                    Nat.div_le_self 18446744073709551615 n
                  omega))
        have h := EvE.land_true (p := Gen.prog) (s := ⟨l4, m, ro⟩)
          (a := (.bin .ne (some IntTy.u64) (.var 0)
            (.cast IntTy.u64 (.const (.int IntTy.i32 0)))))
          (b := (.bin .gt (some IntTy.u64) (.cast IntTy.u64 (.var 1))
            (.bin .div (some IntTy.u64)
              (.const (.int IntTy.u64 18446744073709551615)) (.var 0))))
          hne (by rw [truthy_boolVal]; exact congrArg Res.ok hneT) hgt
          (truthy_boolVal (decide (iszN > 18446744073709551615 / n)))
        simpa [bad, hneT] using h
    by_cases hbad : bad = true
    · have htruth : truthy (boolVal bad) = .ok true := by
        rw [truthy_boolVal]; exact congrArg Res.ok hbad
      have hspecFalse : sparseIndicesSpec n isz off len = false := by
        unfold sparseIndicesSpec
        have h1 : n ≠ 0 := by
          by_cases h : n = 0
          · simp [bad, h] at hbad
          · exact h
        have h2 : iszN > 18446744073709551615 / n := by
          by_cases h : iszN > 18446744073709551615 / n
          · exact h
          · simp [bad, h] at hbad
        have hge := ge_u64_of_div_gt h1 h2
        have hnot : ¬ n * isz.toInt.toNat < 18446744073709551616 := by
          dsimp [iszN] at hge
          omega
        have hposT : decide (0 < isz) = true := decide_eq_true_eq.mpr hiszPos
        have h2dec : decide (n * isz.toInt.toNat < 18446744073709551616) = false :=
          decide_eq_false_iff_not.mpr hnot
        rw [hposT, h2dec]
        rfl
      have hspecNat : (if sparseIndicesSpec n isz off len then (1 : Nat) else 0) = 0 := by
        simp [hspecFalse]
      have hite : ExS Gen.prog ⟨l4, m, ro⟩
          (.ite (.land
            (.bin .ne (some IntTy.u64) (.var 0)
              (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
            (.bin .gt (some IntTy.u64) (.cast IntTy.u64 (.var 1))
              (.bin .div (some IntTy.u64)
                (.const (.int IntTy.u64 18446744073709551615)) (.var 0))))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          (.ret (some (.int IntTy.i32 0))) ⟨l4, m, ro⟩ :=
        ExS.ite (bc := true) hcond htruth (ExS.ret (EvE.const _))
      rw [hspecNat]
      have hseq := ExS.seq hset0 (ExS.seq hskip0 (ExS.seq_ret (b := tailAfterBad) hite))
      refine ⟨⟨l4, m, ro⟩, ?_, rfl⟩
      simpa [restStmt, tailAfterBad] using hseq
    · have hbadF : bad = false := Bool.eq_false_iff.mpr hbad
      have htruth : truthy (boolVal bad) = .ok false := by
        rw [truthy_boolVal]; exact congrArg Res.ok hbadF
      have hskip : ExS Gen.prog ⟨l4, m, ro⟩
          (.ite (.land
            (.bin .ne (some IntTy.u64) (.var 0)
              (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
            (.bin .gt (some IntTy.u64) (.cast IntTy.u64 (.var 1))
              (.bin .div (some IntTy.u64)
                (.const (.int IntTy.u64 18446744073709551615)) (.var 0))))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          .normal ⟨l4, m, ro⟩ :=
        ExS.ite (bc := false) hcond htruth ExS.skip
      have hmulLt : n * iszN < 18446744073709551616 := by
        by_cases hn0 : n = 0
        · subst hn0; simp
        · have hle : ¬ iszN > 18446744073709551615 / n := by
            intro hgt
            apply hbad
            have hneT : decide (n ≠ 0) = true := decide_eq_true_eq.mpr hn0
            have hgtT : decide (iszN > 18446744073709551615 / n) = true :=
              decide_eq_true_eq.mpr hgt
            have : bad = true := by simp [bad, hneT, hgtT]
            exact this
          exact mul_lt_u64_of_le_div hn0 hle
      have hmulE : EvE Gen.prog ⟨l4, m, ro⟩
          (.bin .mul (some IntTy.u64) (.var 0) (.cast IntTy.u64 (.var 1)))
          (.int IntTy.u64 (n * iszN)) :=
        evMulU64 l4 m ro n iszN (.var 0) (.cast IntTy.u64 (.var 1))
          (EvE.var (p := Gen.prog) (s := ⟨l4, m, ro⟩) (i := 0) hl4_0) hcastIsz hmulLt
      let l4b : Locals := l4.upd 4 (.int IntTy.u64 (n * iszN))
      have hset4b : ExS Gen.prog ⟨l4, m, ro⟩
          (.set 4 (.bin .mul (some IntTy.u64) (.var 0) (.cast IntTy.u64 (.var 1)))) .normal
          ⟨l4b, m, ro⟩ :=
        ExS.set (v := .int IntTy.u64 (n * iszN)) hmulE
      have hl4b_2 : l4b 2 = some (.int IntTy.u64 off) := by
        show (l4.upd 4 _) 2 = _; rw [show (l4.upd 4 _) 2 = l4 2 from by simp [Locals.upd]]
        show (loc.upd 4 _) 2 = _; rw [show (loc.upd 4 _) 2 = loc 2 from by simp [Locals.upd]]; exact h2
      have hl4b_3 : l4b 3 = some (.int IntTy.u64 len) := by
        show (l4.upd 4 _) 3 = _; rw [show (l4.upd 4 _) 3 = l4 3 from by simp [Locals.upd]]
        show (loc.upd 4 _) 3 = _; rw [show (loc.upd 4 _) 3 = loc 3 from by simp [Locals.upd]]; exact h3
      have hl4b_4 : l4b 4 = some (.int IntTy.u64 (n * iszN)) := Locals.upd_same l4 4 _
      have hcall : EvE Gen.prog ⟨l4b, m, ro⟩
          (.call 20 [(.var 2), (.var 4), (.var 3)])
          (.int IntTy.i32 (if Validate.fits off (n * iszN) len then 1 else 0)) :=
        evCallRangeFits l4b m ro (.var 2) (.var 4) (.var 3) off (n * iszN) len
          hoff (by omega) hlen
          (EvE.var (p := Gen.prog) (s := ⟨l4b, m, ro⟩) (i := 2) hl4b_2)
          (EvE.var (p := Gen.prog) (s := ⟨l4b, m, ro⟩) (i := 4) hl4b_4)
          (EvE.var (p := Gen.prog) (s := ⟨l4b, m, ro⟩) (i := 3) hl4b_3)
      have htail := ExS.seq hset4b (ExS.ret hcall)
      have hspecTrue : sparseIndicesSpec n isz off len =
          Validate.fits off (n * iszN) len := by
        unfold sparseIndicesSpec
        have hposT : decide (0 < isz) = true := decide_eq_true_eq.mpr hiszPos
        have h2dec : decide (n * isz.toInt.toNat < 18446744073709551616) = true :=
          decide_eq_true_eq.mpr (by simpa [iszN] using hmulLt)
        rw [hposT, h2dec]
        rfl
      have hspecNat : (if sparseIndicesSpec n isz off len then (1 : Nat) else 0) =
          (if Validate.fits off (n * iszN) len then 1 else 0) := by rw [hspecTrue]
      rw [hspecNat]
      have hwhole := ExS.seq hset0 (ExS.seq hskip0 (ExS.seq hskip htail))
      refine ⟨⟨l4b, m, ro⟩, ?_, rfl⟩
      simpa [restStmt, tailAfterBad] using hwhole


theorem evalCast_u64_i32_small (v : Nat) (hv : v < 2147483648) :
    evalCast IntTy.u64 (.int IntTy.i32 v) = .ok (.int IntTy.u64 v) := by
  have hv64 : v < 18446744073709551616 := by omega
  have hnot : ¬ 2147483648 ≤ v := by omega
  have hnn : (0 : Int) ≤ (v : Int) := Int.natCast_nonneg v
  have hv64I : (v : Int) < ((2 ^ 64 : Nat) : Int) := by
    rw [show (2 ^ 64 : Nat) = 18446744073709551616 from by decide]
    exact Int.ofNat_lt.mpr hv64
  have hrem : (↑v : Int) % ((2 ^ 64 : Nat) : Int) = (v : Int) :=
    Int.emod_eq_of_lt hnn hv64I
  have hti : IntTy.toInt IntTy.i32 v = (v : Int) := by
    rw [toInt_i32_eq v (by omega)]
    simp [hnot]
  have hwrap : IntTy.wrap IntTy.u64 (v : Int) = v := by
    unfold IntTy.wrap IntTy.modulus IntTy.u64
    simp only [IntTy.width]
    rw [hrem]
    exact Int.toNat_natCast v
  rw [show evalCast IntTy.u64 (.int IntTy.i32 v)
      = .ok (.int IntTy.u64 (IntTy.wrap IntTy.u64
          (IntTy.toInt IntTy.i32 v))) from rfl]
  rw [hti, hwrap]

def spanCalc (count elem stride : Nat) : Nat :=
  if count = 0 then 0 else (count - 1) * stride + elem

def accessorSpanSpec (count off elem stride bvLen : Nat) : Bool :=
  decide (elem ≤ stride) && decide (spanCalc count elem stride < 18446744073709551616) &&
    Validate.fits off (spanCalc count elem stride) bvLen


def spanTailStmt : Stmt :=
  (.seq
    (.set 5 (.bin .mul (some IntTy.u64) (.var 7) (.var 3)))
    (.seq
      (.ite (.bin .gt (some IntTy.u64) (.var 5)
        (.bin .sub (some IntTy.u64)
          (.const (.int IntTy.u64 18446744073709551615)) (.var 2)))
        (.ret (some (.const (.int IntTy.i32 0)))) .skip)
      (.set 6 (.bin .add (some IntTy.u64) (.var 5) (.var 2)))))

theorem spanTail_fail_exs (loc : Locals) (m : Mem) (ro : Bool)
    (k stride elem last : Nat)
    (hloc7 : loc 7 = some (.int IntTy.u64 k))
    (hloc3 : loc 3 = some (.int IntTy.u64 stride))
    (hloc2 : loc 2 = some (.int IntTy.u64 elem))
    (hk : k < 18446744073709551616) (hstride : stride < 18446744073709551616)
    (helem : elem < 18446744073709551616)
    (hprod : k * stride < 18446744073709551616)
    (hlast : last = k * stride)
    (hfail : last > 18446744073709551615 - elem) :
    ExS Gen.prog ⟨loc, m, ro⟩ spanTailStmt
      (.ret (some (.int IntTy.i32 0)))
      ⟨loc.upd 5 (.int IntTy.u64 last), m, ro⟩ := by
  have hmul : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .mul (some IntTy.u64) (.var 7) (.var 3))
      (.int IntTy.u64 last) := by
    have h := evMulU64 loc m ro k stride (.var 7) (.var 3)
      (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 7) hloc7)
      (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 3) hloc3) hprod
    simpa [hlast] using h
  have hset5 : ExS Gen.prog ⟨loc, m, ro⟩
      (.set 5 (.bin .mul (some IntTy.u64) (.var 7) (.var 3))) .normal
      ⟨loc.upd 5 (.int IntTy.u64 last), m, ro⟩ :=
    ExS.set (v := .int IntTy.u64 last) hmul
  let l5 : Locals := loc.upd 5 (.int IntTy.u64 last)
  have hl5_5 : l5 5 = some (.int IntTy.u64 last) := Locals.upd_same loc 5 _
  have hl5_2 : l5 2 = some (.int IntTy.u64 elem) := by simp [l5, Locals.upd, hloc2]
  have hconst : EvE Gen.prog ⟨l5, m, ro⟩
      (.const (.int IntTy.u64 18446744073709551615))
      (.int IntTy.u64 18446744073709551615) := EvE.const _
  have hsub : EvE Gen.prog ⟨l5, m, ro⟩
      (.bin .sub (some IntTy.u64)
        (.const (.int IntTy.u64 18446744073709551615)) (.var 2))
      (.int IntTy.u64 (18446744073709551615 - elem)) := by
    have h := evSubU64Le l5 m ro 18446744073709551615 elem
      (.const (.int IntTy.u64 18446744073709551615)) (.var 2)
      hconst (EvE.var (p := Gen.prog) (s := ⟨l5, m, ro⟩) (i := 2) hl5_2)
      (by omega)
    simpa using h
  have hlastLt : last < 18446744073709551616 := by
    rw [hlast]; exact hprod
  have hgt : EvE Gen.prog ⟨l5, m, ro⟩
      (.bin .gt (some IntTy.u64) (.var 5)
        (.bin .sub (some IntTy.u64)
          (.const (.int IntTy.u64 18446744073709551615)) (.var 2)))
      (boolVal (decide (last > 18446744073709551615 - elem))) :=
    EvE.bin (EvE.var (p := Gen.prog) (s := ⟨l5, m, ro⟩) (i := 5) hl5_5) hsub
      (evalBin_gt_u64_gen last (18446744073709551615 - elem) hlastLt
        (by have hle : elem ≤ 18446744073709551615 := by omega
            omega))
  have htruth : truthy (boolVal (decide (last > 18446744073709551615 - elem))) = .ok true := by
    rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_true_eq.mpr hfail)
  have hite : ExS Gen.prog ⟨l5, m, ro⟩
      (.ite (.bin .gt (some IntTy.u64) (.var 5)
        (.bin .sub (some IntTy.u64)
          (.const (.int IntTy.u64 18446744073709551615)) (.var 2)))
        (.ret (some (.const (.int IntTy.i32 0)))) .skip)
      (.ret (some (.int IntTy.i32 0))) ⟨l5, m, ro⟩ :=
    ExS.ite (bc := true) hgt htruth (ExS.ret (EvE.const _))
  have htail := ExS.seq_ret (b := .set 6 (.bin .add (some IntTy.u64) (.var 5) (.var 2))) hite
  have hwhole := ExS.seq hset5 htail
  simpa [spanTailStmt] using hwhole

theorem spanTail_ok_exs (loc : Locals) (m : Mem) (ro : Bool)
    (k stride elem last : Nat)
    (hloc7 : loc 7 = some (.int IntTy.u64 k))
    (hloc3 : loc 3 = some (.int IntTy.u64 stride))
    (hloc2 : loc 2 = some (.int IntTy.u64 elem))
    (hk : k < 18446744073709551616) (hstride : stride < 18446744073709551616)
    (helem : elem < 18446744073709551616)
    (hprod : k * stride < 18446744073709551616)
    (hlast : last = k * stride)
    (hok : ¬ last > 18446744073709551615 - elem) :
    ExS Gen.prog ⟨loc, m, ro⟩ spanTailStmt
      .normal
      ⟨(loc.upd 5 (.int IntTy.u64 last)).upd 6
        (.int IntTy.u64 (last + elem)), m, ro⟩ := by
  have hmul : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .mul (some IntTy.u64) (.var 7) (.var 3))
      (.int IntTy.u64 last) := by
    have h := evMulU64 loc m ro k stride (.var 7) (.var 3)
      (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 7) hloc7)
      (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 3) hloc3) hprod
    simpa [hlast] using h
  have hset5 : ExS Gen.prog ⟨loc, m, ro⟩
      (.set 5 (.bin .mul (some IntTy.u64) (.var 7) (.var 3))) .normal
      ⟨loc.upd 5 (.int IntTy.u64 last), m, ro⟩ :=
    ExS.set (v := .int IntTy.u64 last) hmul
  let l5 : Locals := loc.upd 5 (.int IntTy.u64 last)
  have hl5_5 : l5 5 = some (.int IntTy.u64 last) := Locals.upd_same loc 5 _
  have hl5_2 : l5 2 = some (.int IntTy.u64 elem) := by simp [l5, Locals.upd, hloc2]
  have hconst : EvE Gen.prog ⟨l5, m, ro⟩
      (.const (.int IntTy.u64 18446744073709551615))
      (.int IntTy.u64 18446744073709551615) := EvE.const _
  have hsub : EvE Gen.prog ⟨l5, m, ro⟩
      (.bin .sub (some IntTy.u64)
        (.const (.int IntTy.u64 18446744073709551615)) (.var 2))
      (.int IntTy.u64 (18446744073709551615 - elem)) := by
    have h := evSubU64Le l5 m ro 18446744073709551615 elem
      (.const (.int IntTy.u64 18446744073709551615)) (.var 2)
      hconst (EvE.var (p := Gen.prog) (s := ⟨l5, m, ro⟩) (i := 2) hl5_2)
      (by omega)
    simpa using h
  have hlastLt : last < 18446744073709551616 := by
    rw [hlast]; exact hprod
  have hgt : EvE Gen.prog ⟨l5, m, ro⟩
      (.bin .gt (some IntTy.u64) (.var 5)
        (.bin .sub (some IntTy.u64)
          (.const (.int IntTy.u64 18446744073709551615)) (.var 2)))
      (boolVal (decide (last > 18446744073709551615 - elem))) :=
    EvE.bin (EvE.var (p := Gen.prog) (s := ⟨l5, m, ro⟩) (i := 5) hl5_5) hsub
      (evalBin_gt_u64_gen last (18446744073709551615 - elem) hlastLt
        (by have hle : elem ≤ 18446744073709551615 := by omega
            omega))
  have hgtF : decide (last > 18446744073709551615 - elem) = false :=
    decide_eq_false_iff_not.mpr hok
  have htruth : truthy (boolVal (decide (last > 18446744073709551615 - elem))) = .ok false := by
    rw [truthy_boolVal]; exact congrArg Res.ok hgtF
  have hskip : ExS Gen.prog ⟨l5, m, ro⟩
      (.ite (.bin .gt (some IntTy.u64) (.var 5)
        (.bin .sub (some IntTy.u64)
          (.const (.int IntTy.u64 18446744073709551615)) (.var 2)))
        (.ret (some (.const (.int IntTy.i32 0)))) .skip)
      .normal ⟨l5, m, ro⟩ :=
    ExS.ite (bc := false) hgt htruth ExS.skip
  have hsumLt : last + elem < 18446744073709551616 := by omega
  have hadd : EvE Gen.prog ⟨l5, m, ro⟩
      (.bin .add (some IntTy.u64) (.var 5) (.var 2))
      (.int IntTy.u64 (last + elem)) :=
    evAddU64 l5 m ro last elem (.var 5) (.var 2)
      (EvE.var (p := Gen.prog) (s := ⟨l5, m, ro⟩) (i := 5) hl5_5)
      (EvE.var (p := Gen.prog) (s := ⟨l5, m, ro⟩) (i := 2) hl5_2) hsumLt
  have hset6 : ExS Gen.prog ⟨l5, m, ro⟩
      (.set 6 (.bin .add (some IntTy.u64) (.var 5) (.var 2))) .normal
      ⟨l5.upd 6 (.int IntTy.u64 (last + elem)), m, ro⟩ :=
    ExS.set (v := .int IntTy.u64 (last + elem)) hadd
  have htail := ExS.seq hskip hset6
  have hwhole := ExS.seq hset5 htail
  simpa [spanTailStmt] using hwhole



theorem spanTailCall_exs (loc : Locals) (m : Mem) (ro : Bool)
    (k stride elem off bvLen : Nat)
    (hloc7 : loc 7 = some (.int IntTy.u64 k))
    (hloc3 : loc 3 = some (.int IntTy.u64 stride))
    (hloc2 : loc 2 = some (.int IntTy.u64 elem))
    (hloc1 : loc 1 = some (.int IntTy.u64 off))
    (hloc4 : loc 4 = some (.int IntTy.u64 bvLen))
    (hk : k < 18446744073709551616) (hstride : stride < 18446744073709551616)
    (helem : elem < 18446744073709551616) (hoff : off < 18446744073709551616)
    (hbv : bvLen < 18446744073709551616)
    (hprod : k * stride < 18446744073709551616) :
    ∃ s', ExS Gen.prog ⟨loc, m, ro⟩
      (.seq spanTailStmt (.ret (some (.call 20 [(.var 1), (.var 6), (.var 4)]))))
      (.ret (some (.int IntTy.i32
        (if k * stride + elem < 18446744073709551616 then
          if Validate.fits off (k * stride + elem) bvLen then 1 else 0
        else 0)))) s' ∧ s'.mem = m := by
  let last : Nat := k * stride
  let span : Nat := last + elem
  by_cases hspan : span < 18446744073709551616
  · have hok : ¬ last > 18446744073709551615 - elem := by dsimp [last, span] at hspan ⊢; omega
    have htail := spanTail_ok_exs loc m ro k stride elem last hloc7 hloc3 hloc2
      hk hstride helem hprod rfl hok
    let lfin : Locals := (loc.upd 5 (.int IntTy.u64 last)).upd 6 (.int IntTy.u64 (last + elem))
    have hlfin_1 : lfin 1 = some (.int IntTy.u64 off) := by simp [lfin, Locals.upd, hloc1]
    have hlfin_4 : lfin 4 = some (.int IntTy.u64 bvLen) := by simp [lfin, Locals.upd, hloc4]
    have hlfin_6 : lfin 6 = some (.int IntTy.u64 (last + elem)) := by simp [lfin, Locals.upd]
    have hcall : EvE Gen.prog ⟨lfin, m, ro⟩
        (.call 20 [(.var 1), (.var 6), (.var 4)])
        (.int IntTy.i32 (if Validate.fits off (last + elem) bvLen then 1 else 0)) :=
      evCallRangeFits lfin m ro (.var 1) (.var 6) (.var 4) off (last + elem) bvLen
        hoff (by dsimp [last, span] at hspan; omega) hbv
        (EvE.var (p := Gen.prog) (s := ⟨lfin, m, ro⟩) (i := 1) hlfin_1)
        (EvE.var (p := Gen.prog) (s := ⟨lfin, m, ro⟩) (i := 6) hlfin_6)
        (EvE.var (p := Gen.prog) (s := ⟨lfin, m, ro⟩) (i := 4) hlfin_4)
    have hret := ExS.ret hcall
    have hall := ExS.seq htail hret
    have hval : (if k * stride + elem < 18446744073709551616 then
          if Validate.fits off (k * stride + elem) bvLen then 1 else 0
        else 0) = (if Validate.fits off (last + elem) bvLen then 1 else 0) := by
      have hspan' := hspan
      dsimp [last, span] at hspan' ⊢
      rw [if_pos hspan']
    rw [hval]
    refine ⟨⟨lfin, m, ro⟩, ?_, rfl⟩
    exact hall
  · have hfail : last > 18446744073709551615 - elem := by
      dsimp [last, span] at hspan ⊢; omega
    have htail := spanTail_fail_exs loc m ro k stride elem last hloc7 hloc3 hloc2
      hk hstride helem hprod rfl hfail
    have hall := ExS.seq_ret (b := .ret (some (.call 20 [(.var 1), (.var 6), (.var 4)]))) htail
    have hval : (if k * stride + elem < 18446744073709551616 then
          if Validate.fits off (k * stride + elem) bvLen then 1 else 0
        else 0) = 0 := by
      dsimp [last, span] at hspan
      rw [if_neg hspan]
    rw [hval]
    exact ⟨⟨loc.upd 5 (.int IntTy.u64 last), m, ro⟩, hall, rfl⟩


theorem spanFinalCall_exs (loc : Locals) (m : Mem) (ro : Bool)
    (off span bvLen : Nat)
    (h1 : loc 1 = some (.int IntTy.u64 off))
    (h6 : loc 6 = some (.int IntTy.u64 span))
    (h4 : loc 4 = some (.int IntTy.u64 bvLen))
    (hoff : off < 18446744073709551616) (hspan : span < 18446744073709551616)
    (hbv : bvLen < 18446744073709551616) :
    ExS Gen.prog ⟨loc, m, ro⟩
      (.ret (some (.call 20 [(.var 1), (.var 6), (.var 4)])))
      (.ret (some (.int IntTy.i32 (if Validate.fits off span bvLen then 1 else 0))))
      ⟨loc, m, ro⟩ := by
  have hcall := evCallRangeFits loc m ro (.var 1) (.var 6) (.var 4) off span bvLen
    hoff hspan hbv
    (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 1) h1)
    (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 6) h6)
    (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 4) h4)
  exact ExS.ret hcall

theorem accessor_span_ok_correct (loc : Locals) (m : Mem) (ro : Bool)
    (count off elem stride bvLen : Nat)
    (h0 : loc 0 = some (.int IntTy.u64 count))
    (h1 : loc 1 = some (.int IntTy.u64 off))
    (h2 : loc 2 = some (.int IntTy.u64 elem))
    (h3 : loc 3 = some (.int IntTy.u64 stride))
    (h4 : loc 4 = some (.int IntTy.u64 bvLen))
    (hcnt : count < 18446744073709551616) (hoff : off < 18446744073709551616)
    (helem : elem < 18446744073709551616) (hstride : stride < 18446744073709551616)
    (hbv : bvLen < 18446744073709551616) :
    ∃ s', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__accessor_span_ok.body
      (.ret (some (.int IntTy.i32
        (if accessorSpanSpec count off elem stride bvLen then 1 else 0)))) s' ∧
      s'.mem = m := by
  let retCall : Stmt := .ret (some (.call 20 [(.var 1), (.var 6), (.var 4)]))
  let ovIte : Stmt :=
    (.ite (.land
      (.bin .ne (some IntTy.u64) (.var 7)
        (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
      (.bin .gt (some IntTy.u64) (.var 3)
        (.bin .div (some IntTy.u64)
          (.const (.int IntTy.u64 18446744073709551615)) (.var 7))))
      (.ret (some (.const (.int IntTy.i32 0)))) .skip)
  let innerCount : Stmt :=
    (.seq (.set 7 (.bin .sub (some IntTy.u64) (.var 0)
      (.cast IntTy.u64 (.const (.int IntTy.u32 1)))))
      (.seq ovIte spanTailStmt))
  let countIte : Stmt :=
    (.ite (.bin .gt (some IntTy.u64) (.var 0)
      (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) innerCount .skip)
  let afterFirst : Stmt := .seq countIte retCall
  have hbody : Gen.tg3__accessor_span_ok.body =
    (.seq (.set 5 (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
      (.seq (.set 6 (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
        (.seq
          (.ite (.bin .lt (some IntTy.u64) (.var 3) (.var 2))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          afterFirst))) := by
    dsimp [afterFirst, countIte, innerCount, ovIte, retCall]; rfl
  rw [hbody]
  have hset5 : ExS Gen.prog ⟨loc, m, ro⟩
      (.set 5 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal
      ⟨loc.upd 5 (.int IntTy.u64 0), m, ro⟩ :=
    ExS.set (i := 5) (EvE.cast (EvE.const _) evalCast_u64_i32_zero)
  let l5 : Locals := loc.upd 5 (.int IntTy.u64 0)
  have hl5_5 : l5 5 = some (.int IntTy.u64 0) := Locals.upd_same loc 5 _
  have hl5_0 : l5 0 = some (.int IntTy.u64 count) := by simp [l5, Locals.upd, h0]
  have hl5_1 : l5 1 = some (.int IntTy.u64 off) := by simp [l5, Locals.upd, h1]
  have hl5_2 : l5 2 = some (.int IntTy.u64 elem) := by simp [l5, Locals.upd, h2]
  have hl5_3 : l5 3 = some (.int IntTy.u64 stride) := by simp [l5, Locals.upd, h3]
  have hl5_4 : l5 4 = some (.int IntTy.u64 bvLen) := by simp [l5, Locals.upd, h4]
  have hset6 : ExS Gen.prog ⟨l5, m, ro⟩
      (.set 6 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal
      ⟨l5.upd 6 (.int IntTy.u64 0), m, ro⟩ :=
    ExS.set (i := 6) (EvE.cast (EvE.const _) evalCast_u64_i32_zero)
  let l6 : Locals := l5.upd 6 (.int IntTy.u64 0)
  have hl6_0 : l6 0 = some (.int IntTy.u64 count) := by simp [l6, Locals.upd, hl5_0]
  have hl6_1 : l6 1 = some (.int IntTy.u64 off) := by simp [l6, Locals.upd, hl5_1]
  have hl6_2 : l6 2 = some (.int IntTy.u64 elem) := by simp [l6, Locals.upd, hl5_2]
  have hl6_3 : l6 3 = some (.int IntTy.u64 stride) := by simp [l6, Locals.upd, hl5_3]
  have hl6_4 : l6 4 = some (.int IntTy.u64 bvLen) := by simp [l6, Locals.upd, hl5_4]
  have hl6_6 : l6 6 = some (.int IntTy.u64 0) := by simp [l6, Locals.upd]
  have hltE : EvE Gen.prog ⟨l6, m, ro⟩
      (.bin .lt (some IntTy.u64) (.var 3) (.var 2))
      (boolVal (decide (stride < elem))) :=
    evLtU64 l6 m ro stride elem (.var 3) (.var 2)
      (EvE.var (p := Gen.prog) (s := ⟨l6, m, ro⟩) (i := 3) hl6_3)
      (EvE.var (p := Gen.prog) (s := ⟨l6, m, ro⟩) (i := 2) hl6_2)
  by_cases hse : stride < elem
  · have htruth : truthy (boolVal (decide (stride < elem))) = .ok true := by
      rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_true_eq.mpr hse)
    have hite : ExS Gen.prog ⟨l6, m, ro⟩
        (.ite (.bin .lt (some IntTy.u64) (.var 3) (.var 2))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        (.ret (some (.int IntTy.i32 0))) ⟨l6, m, ro⟩ :=
      ExS.ite (a := .ret (some (.const (.int IntTy.i32 0)))) (b := .skip)
        (bc := true) hltE htruth (ExS.ret (EvE.const (v := .int IntTy.i32 0)))
    have hspecFalse : accessorSpanSpec count off elem stride bvLen = false := by
      unfold accessorSpanSpec
      have hdec : decide (elem ≤ stride) = false :=
        decide_eq_false_iff_not.mpr (by omega)
      rw [hdec]; rfl
    have hspecNat : (if accessorSpanSpec count off elem stride bvLen then (1 : Nat) else 0) = 0 := by
      simp [hspecFalse]
    rw [hspecNat]
    have hseq := ExS.seq hset5 (ExS.seq hset6
      (ExS.seq_ret (b := afterFirst) hite))
    refine ⟨⟨l6, m, ro⟩, ?_, rfl⟩
    simpa [afterFirst, countIte, innerCount, ovIte, retCall] using hseq
  · have hleSE : elem ≤ stride := by omega
    have hltF : decide (stride < elem) = false := decide_eq_false_iff_not.mpr hse
    have htruth : truthy (boolVal (decide (stride < elem))) = .ok false := by
          simpa [truthy_boolVal] using congrArg Res.ok hltF
    have hskipFirst : ExS Gen.prog ⟨l6, m, ro⟩
        (.ite (.bin .lt (some IntTy.u64) (.var 3) (.var 2))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        .normal ⟨l6, m, ro⟩ := ExS.ite (bc := false) hltE htruth ExS.skip
    have hcast0 : EvE Gen.prog ⟨l6, m, ro⟩
        (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
      EvE.cast (EvE.const _) evalCast_u64_i32_zero
    have hgtCount : EvE Gen.prog ⟨l6, m, ro⟩
        (.bin .gt (some IntTy.u64) (.var 0)
          (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
        (boolVal (decide (count > 0))) :=
      EvE.bin (EvE.var (p := Gen.prog) (s := ⟨l6, m, ro⟩) (i := 0) hl6_0) hcast0
        (evalBin_gt_u64_gen count 0 hcnt (by decide))
    by_cases hcnt0 : count = 0
    · have hcountF : decide (count > 0) = false := by
        have : ¬ count > 0 := by omega
        exact decide_eq_false_iff_not.mpr this
      have htruthC : truthy (boolVal (decide (count > 0))) = .ok false := by
          simpa [truthy_boolVal] using congrArg Res.ok hcountF
      have hskipCount : ExS Gen.prog ⟨l6, m, ro⟩ countIte .normal ⟨l6, m, ro⟩ :=
        ExS.ite (bc := false) hgtCount htruthC ExS.skip
      have hfinal := spanFinalCall_exs l6 m ro off 0 bvLen hl6_1 hl6_6 hl6_4 hoff (by decide) hbv
      have hspecEq : accessorSpanSpec count off elem stride bvLen =
          Validate.fits off 0 bvLen := by
        unfold accessorSpanSpec spanCalc
        have hc : count = 0 := hcnt0
        rw [if_pos hc]
        have h1' : decide (elem ≤ stride) = true := decide_eq_true_eq.mpr hleSE
        have h2' : decide ((0 : Nat) < 18446744073709551616) = true := by decide
        rw [h1', h2']; rfl
      rw [show (if accessorSpanSpec count off elem stride bvLen then (1 : Nat) else 0) =
          (if Validate.fits off 0 bvLen then 1 else 0) by rw [hspecEq]]
      have hAfter := ExS.seq hskipCount hfinal
      have hseq := ExS.seq hset5 (ExS.seq hset6 (ExS.seq hskipFirst hAfter))
      refine ⟨⟨l6, m, ro⟩, ?_, rfl⟩
      simpa [afterFirst, countIte, innerCount, ovIte, retCall] using hseq
    · have hcountT : decide (count > 0) = true := decide_eq_true_eq.mpr (by omega)
      have htruthC : truthy (boolVal (decide (count > 0))) = .ok true := by
          simpa [truthy_boolVal] using congrArg Res.ok hcountT
      have hnum : 1 ≤ count := by omega
      have hcast1 : EvE Gen.prog ⟨l6, m, ro⟩
          (.cast IntTy.u64 (.const (.int IntTy.u32 1))) (.int IntTy.u64 1) :=
        EvE.cast (EvE.const _) (evalCast_u64_i32_small 1 (by decide))
      have hsub7 : EvE Gen.prog ⟨l6, m, ro⟩
          (.bin .sub (some IntTy.u64) (.var 0)
            (.cast IntTy.u64 (.const (.int IntTy.u32 1))))
          (.int IntTy.u64 (count - 1)) :=
        evSubU64Le l6 m ro count 1 (.var 0)
          (.cast IntTy.u64 (.const (.int IntTy.u32 1)))
          (EvE.var (p := Gen.prog) (s := ⟨l6, m, ro⟩) (i := 0) hl6_0) hcast1 hnum
      have hset7 : ExS Gen.prog ⟨l6, m, ro⟩
          (.set 7 (.bin .sub (some IntTy.u64) (.var 0)
            (.cast IntTy.u64 (.const (.int IntTy.u32 1))))) .normal
          ⟨l6.upd 7 (.int IntTy.u64 (count - 1)), m, ro⟩ :=
        ExS.set (i := 7) (v := .int IntTy.u64 (count - 1)) hsub7
      let l7 : Locals := l6.upd 7 (.int IntTy.u64 (count - 1))
      let k : Nat := count - 1
      have hl7_7 : l7 7 = some (.int IntTy.u64 k) := by simp [l7, k, Locals.upd]
      have hl7_3 : l7 3 = some (.int IntTy.u64 stride) := by simp [l7, Locals.upd, hl6_3]
      have hl7_2 : l7 2 = some (.int IntTy.u64 elem) := by simp [l7, Locals.upd, hl6_2]
      have hl7_1 : l7 1 = some (.int IntTy.u64 off) := by simp [l7, Locals.upd, hl6_1]
      have hl7_4 : l7 4 = some (.int IntTy.u64 bvLen) := by simp [l7, Locals.upd, hl6_4]
      have hkLt : k < 18446744073709551616 := by dsimp [k]; omega
      have hcast0l7 : EvE Gen.prog ⟨l7, m, ro⟩
          (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
        EvE.cast (EvE.const _) evalCast_u64_i32_zero
      have hneK : EvE Gen.prog ⟨l7, m, ro⟩
          (.bin .ne (some IntTy.u64) (.var 7)
            (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
          (boolVal (decide (k ≠ 0))) := by
        have h := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨l7, m, ro⟩) (i := 7) hl7_7) hcast0l7
          (evalBin_ne_u64_gen k 0 hkLt (by decide))
        simpa using h
      have hspecSpan : spanCalc count elem stride = k * stride + elem := by
        unfold spanCalc
        have hne : count ≠ 0 := by omega
        rw [if_neg (by simp [hne])]
      by_cases hk0 : k = 0
      · have hneF : decide (k ≠ 0) = false := by
          have : ¬ k ≠ 0 := by omega
          exact decide_eq_false_iff_not.mpr this
        have hneTruth : truthy (boolVal (decide (k ≠ 0))) = .ok false := by
          simpa [truthy_boolVal] using congrArg Res.ok hneF
        have hskipOv : ExS Gen.prog ⟨l7, m, ro⟩ ovIte .normal ⟨l7, m, ro⟩ := by
          have h := EvE.land_false (p := Gen.prog) (s := ⟨l7, m, ro⟩)
            (a := (.bin .ne (some IntTy.u64) (.var 7)
              (.cast IntTy.u64 (.const (.int IntTy.i32 0)))))
            (b := (.bin .gt (some IntTy.u64) (.var 3)
              (.bin .div (some IntTy.u64)
                (.const (.int IntTy.u64 18446744073709551615)) (.var 7))))
            hneK hneTruth
          refine ExS.ite (bc := false) h ?_ ExS.skip
          simp [truthy_boolVal]
        have hprod0 : k * stride < 18446744073709551616 := by
          have hk0' : k = 0 := hk0
          rw [hk0']; simp
        have hok0 : ¬ k * stride > 18446744073709551615 - elem := by
          have hk0' : k = 0 := hk0
          rw [hk0']; simp
        have htail := spanTail_ok_exs l7 m ro k stride elem (k * stride)
          hl7_7 hl7_3 hl7_2 hkLt hstride helem hprod0 rfl hok0
        let lfinL : Locals := (l7.upd 5 (.int IntTy.u64 (k * stride))).upd 6
          (.int IntTy.u64 (k * stride + elem))
        let lfin : State := ⟨lfinL, m, ro⟩
        have hlfin_1 : lfinL 1 = some (.int IntTy.u64 off) := by simp [lfinL, Locals.upd, hl7_1]
        have hlfin_6 : lfinL 6 = some (.int IntTy.u64 (k * stride + elem)) := by
          simp [lfinL, Locals.upd]
        have hlfin_4 : lfinL 4 = some (.int IntTy.u64 bvLen) := by simp [lfinL, Locals.upd, hl7_4]
        have hspecTail : k * stride + elem < 18446744073709551616 := by
          have hk0' : k = 0 := hk0
          rw [hk0']; simpa using helem
        have hfinal := spanFinalCall_exs lfinL m ro off (k * stride + elem) bvLen
          hlfin_1 hlfin_6 hlfin_4 hoff hspecTail hbv
        have hcomb : ExS Gen.prog ⟨l7, m, ro⟩ (.seq ovIte spanTailStmt) .normal lfin :=
          ExS.seq hskipOv htail
        have hAfter' : ExS Gen.prog ⟨l6, m, ro⟩ afterFirst
            (.ret (some (.int IntTy.i32 (if Validate.fits off (k * stride + elem) bvLen then 1 else 0))))
            lfin := by
          refine ExS.seq ?_ hfinal
          exact ExS.ite (bc := true) hgtCount htruthC (ExS.seq hset7 hcomb)
        have hseq := ExS.seq hset5 (ExS.seq hset6 (ExS.seq hskipFirst hAfter'))
        have hspecEq : accessorSpanSpec count off elem stride bvLen =
            (if k * stride + elem < 18446744073709551616 then
              Validate.fits off (k * stride + elem) bvLen else false) := by
          unfold accessorSpanSpec
          rw [hspecSpan]
          have h1' : decide (elem ≤ stride) = true := decide_eq_true_eq.mpr hleSE
          have h2' : decide (k * stride + elem < 18446744073709551616) = true :=
            decide_eq_true_eq.mpr hspecTail
          rw [h1', h2', if_pos hspecTail]; simp
        have hrhs : (if k * stride + elem < 18446744073709551616 then
              Validate.fits off (k * stride + elem) bvLen else false) =
            Validate.fits off (k * stride + elem) bvLen := by
          rw [if_pos hspecTail]
        have hshowEq : (if accessorSpanSpec count off elem stride bvLen then (1 : Nat) else 0) =
            (if Validate.fits off (k * stride + elem) bvLen then 1 else 0) := by
          rw [hspecEq, hrhs]
        rw [hshowEq]
        exact ⟨lfin, by simpa [afterFirst, countIte, innerCount, ovIte, retCall] using hseq, rfl⟩
      · have hneT : decide (k ≠ 0) = true := decide_eq_true_eq.mpr hk0
        have hneTruth : truthy (boolVal (decide (k ≠ 0))) = .ok true := by
          simpa [truthy_boolVal] using congrArg Res.ok hneT
        have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        have hconstMax : EvE Gen.prog ⟨l7, m, ro⟩
            (.const (.int IntTy.u64 18446744073709551615))
            (.int IntTy.u64 18446744073709551615) := EvE.const _
        have hdiv : EvE Gen.prog ⟨l7, m, ro⟩
            (.bin .div (some IntTy.u64)
              (.const (.int IntTy.u64 18446744073709551615)) (.var 7))
            (.int IntTy.u64 (18446744073709551615 / k)) :=
          evDivU64 l7 m ro 18446744073709551615 k
            (.const (.int IntTy.u64 18446744073709551615)) (.var 7)
            hconstMax (EvE.var (p := Gen.prog) (s := ⟨l7, m, ro⟩) (i := 7) hl7_7) hk0
        have hdivLt : 18446744073709551615 / k < 18446744073709551616 := by
          have := Nat.div_le_self 18446744073709551615 k; omega
        have hgtDiv : EvE Gen.prog ⟨l7, m, ro⟩
            (.bin .gt (some IntTy.u64) (.var 3)
              (.bin .div (some IntTy.u64)
                (.const (.int IntTy.u64 18446744073709551615)) (.var 7)))
            (boolVal (decide (stride > 18446744073709551615 / k))) :=
          EvE.bin (EvE.var (p := Gen.prog) (s := ⟨l7, m, ro⟩) (i := 3) hl7_3) hdiv
            (evalBin_gt_u64_gen stride _ hstride hdivLt)
        have hlandE : EvE Gen.prog ⟨l7, m, ro⟩
            (.land
              (.bin .ne (some IntTy.u64) (.var 7)
                (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
              (.bin .gt (some IntTy.u64) (.var 3)
                (.bin .div (some IntTy.u64)
                  (.const (.int IntTy.u64 18446744073709551615)) (.var 7))))
            (boolVal (decide (k ≠ 0) && decide (stride > 18446744073709551615 / k))) :=
          EvE.land_bool hneK hgtDiv
        by_cases hgt : stride > 18446744073709551615 / k
        · have hlandT : (decide (k ≠ 0) && decide (stride > 18446744073709551615 / k)) = true := by
            simp [hneT, decide_eq_true_eq.mpr hgt]
          have htruthL : truthy (boolVal (decide (k ≠ 0) && decide (stride > 18446744073709551615 / k))) = .ok true := by
            simpa [truthy_boolVal] using congrArg Res.ok hlandT
          have hov : ExS Gen.prog ⟨l7, m, ro⟩ ovIte
              (.ret (some (.int IntTy.i32 0))) ⟨l7, m, ro⟩ :=
            ExS.ite (bc := true) hlandE htruthL
              (ExS.ret (EvE.const _))
          have htail : ExS Gen.prog ⟨l7, m, ro⟩ (.seq ovIte spanTailStmt)
              (.ret (some (.int IntTy.i32 0))) ⟨l7, m, ro⟩ :=
            ExS.seq_ret (b := spanTailStmt) hov
          have hinner : ExS Gen.prog ⟨l6, m, ro⟩ innerCount
              (.ret (some (.int IntTy.i32 0))) ⟨l7, m, ro⟩ :=
            ExS.seq hset7 htail
          have hci : ExS Gen.prog ⟨l6, m, ro⟩ countIte
              (.ret (some (.int IntTy.i32 0))) ⟨l7, m, ro⟩ :=
            ExS.ite (a := innerCount) (b := .skip) (bc := true) hgtCount htruthC hinner
          have haf : ExS Gen.prog ⟨l6, m, ro⟩ afterFirst
              (.ret (some (.int IntTy.i32 0))) ⟨l7, m, ro⟩ :=
            ExS.seq_ret (b := retCall) hci
          have hspecFalse : accessorSpanSpec count off elem stride bvLen = false := by
            unfold accessorSpanSpec
            rw [hspecSpan]
            have hge := ge_u64_of_div_gt hk0 hgt
            have hnot : ¬ k * stride + elem < 18446744073709551616 := by omega
            have h1' : decide (elem ≤ stride) = true := decide_eq_true_eq.mpr hleSE
            have h2' : decide (k * stride + elem < 18446744073709551616) = false :=
              decide_eq_false_iff_not.mpr hnot
            rw [h1', h2']; rfl
          rw [show (if accessorSpanSpec count off elem stride bvLen then (1 : Nat) else 0) = 0 by
            simp [hspecFalse]]
          have hseq := ExS.seq hset5 (ExS.seq hset6 (ExS.seq hskipFirst haf))
          refine ⟨⟨l7, m, ro⟩, ?_, rfl⟩
          simpa [afterFirst, countIte, innerCount, ovIte, retCall] using hseq
        · have hleDiv : stride ≤ 18446744073709551615 / k := by omega
          have hgtF : decide (stride > 18446744073709551615 / k) = false :=
            decide_eq_false_iff_not.mpr hgt
          have hlandF : (decide (k ≠ 0) && decide (stride > 18446744073709551615 / k)) = false := by
            simp [hgtF]
          have htruthL : truthy (boolVal (decide (k ≠ 0) && decide (stride > 18446744073709551615 / k))) = .ok false := by
            simpa [truthy_boolVal] using congrArg Res.ok hlandF
          have hskipOv : ExS Gen.prog ⟨l7, m, ro⟩ ovIte .normal ⟨l7, m, ro⟩ :=
            ExS.ite (bc := false) hlandE htruthL ExS.skip
          have hprod : k * stride < 18446744073709551616 :=
            mul_lt_u64_of_le_div hk0 (by omega)
          by_cases hspan : k * stride + elem < 18446744073709551616
          · have hok : ¬ k * stride > 18446744073709551615 - elem := by omega
            have htail := spanTail_ok_exs l7 m ro k stride elem (k * stride)
              hl7_7 hl7_3 hl7_2 hkLt hstride helem hprod rfl hok
            let lfinL : Locals := (l7.upd 5 (.int IntTy.u64 (k * stride))).upd 6
              (.int IntTy.u64 (k * stride + elem))
            let lfin : State := ⟨lfinL, m, ro⟩
            have hlfin_1 : lfinL 1 = some (.int IntTy.u64 off) := by simp [lfinL, Locals.upd, hl7_1]
            have hlfin_6 : lfinL 6 = some (.int IntTy.u64 (k * stride + elem)) := by
              simp [lfinL, Locals.upd]
            have hlfin_4 : lfinL 4 = some (.int IntTy.u64 bvLen) := by simp [lfinL, Locals.upd, hl7_4]
            have hfinal := spanFinalCall_exs lfinL m ro off (k * stride + elem) bvLen
              hlfin_1 hlfin_6 hlfin_4 hoff hspan hbv
            have hcomb : ExS Gen.prog ⟨l7, m, ro⟩ (.seq ovIte spanTailStmt) .normal lfin :=
              ExS.seq hskipOv htail
            have hAfter' : ExS Gen.prog ⟨l6, m, ro⟩ afterFirst
                (.ret (some (.int IntTy.i32 (if Validate.fits off (k * stride + elem) bvLen then 1 else 0))))
                lfin := by
              refine ExS.seq ?_ hfinal
              exact ExS.ite (bc := true) hgtCount htruthC (ExS.seq hset7 hcomb)
            have hseq := ExS.seq hset5 (ExS.seq hset6 (ExS.seq hskipFirst hAfter'))
            have hspecEq : accessorSpanSpec count off elem stride bvLen =
                Validate.fits off (k * stride + elem) bvLen := by
              unfold accessorSpanSpec
              rw [hspecSpan]
              have h1' : decide (elem ≤ stride) = true := decide_eq_true_eq.mpr hleSE
              have h2' : decide (k * stride + elem < 18446744073709551616) = true :=
                decide_eq_true_eq.mpr hspan
              rw [h1', h2']; rfl
            rw [show (if accessorSpanSpec count off elem stride bvLen then (1 : Nat) else 0) =
                (if Validate.fits off (k * stride + elem) bvLen then 1 else 0) by rw [hspecEq]]
            refine ⟨lfin, ?_, rfl⟩
            simpa [afterFirst, countIte, innerCount, ovIte, retCall] using hseq
          · have hfail : k * stride > 18446744073709551615 - elem := by omega
            have htail := spanTail_fail_exs l7 m ro k stride elem (k * stride)
              hl7_7 hl7_3 hl7_2 hkLt hstride helem hprod rfl hfail
            have hovTail : ExS Gen.prog ⟨l7, m, ro⟩ (.seq ovIte spanTailStmt)
                (.ret (some (.int IntTy.i32 0)))
                ⟨l7.upd 5 (.int IntTy.u64 (k * stride)), m, ro⟩ :=
              ExS.seq hskipOv htail
            have hinner : ExS Gen.prog ⟨l6, m, ro⟩ innerCount
                (.ret (some (.int IntTy.i32 0)))
                ⟨l7.upd 5 (.int IntTy.u64 (k * stride)), m, ro⟩ :=
              ExS.seq hset7 hovTail
            have hci : ExS Gen.prog ⟨l6, m, ro⟩ countIte
                (.ret (some (.int IntTy.i32 0)))
                ⟨l7.upd 5 (.int IntTy.u64 (k * stride)), m, ro⟩ :=
              ExS.ite (a := innerCount) (b := .skip) (bc := true) hgtCount htruthC hinner
            have haf : ExS Gen.prog ⟨l6, m, ro⟩ afterFirst
                (.ret (some (.int IntTy.i32 0)))
                ⟨l7.upd 5 (.int IntTy.u64 (k * stride)), m, ro⟩ :=
              ExS.seq_ret (b := retCall) hci
            have hspecEq : accessorSpanSpec count off elem stride bvLen = false := by
              unfold accessorSpanSpec
              rw [hspecSpan]
              have h1' : decide (elem ≤ stride) = true := decide_eq_true_eq.mpr hleSE
              have h2' : decide (k * stride + elem < 18446744073709551616) = false :=
                decide_eq_false_iff_not.mpr hspan
              rw [h1', h2']; rfl
            rw [show (if accessorSpanSpec count off elem stride bvLen then (1 : Nat) else 0) = 0 by
              simp [hspecEq]]
            have hseq := ExS.seq hset5 (ExS.seq hset6 (ExS.seq hskipFirst haf))
            refine ⟨⟨l7.upd 5 (.int IntTy.u64 (k * stride)), m, ro⟩, ?_, rfl⟩
            -- final state after htail fail is l7.upd5 last
            simpa [afterFirst, countIte, innerCount, ovIte, retCall] using hseq


theorem evCallSpanOk (loc : Locals) (m : Mem) (ro : Bool)
    (count off elem stride bvLen : Nat)
    (e0 e1 e2 e3 e4 : Expr)
    (hcnt : count < 18446744073709551616) (hoff : off < 18446744073709551616)
    (helem : elem < 18446744073709551616) (hstride : stride < 18446744073709551616)
    (hbv : bvLen < 18446744073709551616)
    (h0 : EvE Gen.prog ⟨loc, m, ro⟩ e0 (.int IntTy.u64 count))
    (h1 : EvE Gen.prog ⟨loc, m, ro⟩ e1 (.int IntTy.u64 off))
    (h2 : EvE Gen.prog ⟨loc, m, ro⟩ e2 (.int IntTy.u64 elem))
    (h3 : EvE Gen.prog ⟨loc, m, ro⟩ e3 (.int IntTy.u64 stride))
    (h4 : EvE Gen.prog ⟨loc, m, ro⟩ e4 (.int IntTy.u64 bvLen)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.call 43 [e0, e1, e2, e3, e4])
      (.int IntTy.i32
        (if accessorSpanSpec count off elem stride bvLen then 1 else 0)) := by
  let vs : List Val := [.int IntTy.u64 count, .int IntTy.u64 off,
    .int IntTy.u64 elem, .int IntTy.u64 stride, .int IntTy.u64 bvLen]
  have hfl0 : frameLocals Gen.tg3__accessor_span_ok.params vs 0 =
      some (.int IntTy.u64 count) := rfl
  have hfl1 : frameLocals Gen.tg3__accessor_span_ok.params vs 1 =
      some (.int IntTy.u64 off) := rfl
  have hfl2 : frameLocals Gen.tg3__accessor_span_ok.params vs 2 =
      some (.int IntTy.u64 elem) := rfl
  have hfl3 : frameLocals Gen.tg3__accessor_span_ok.params vs 3 =
      some (.int IntTy.u64 stride) := rfl
  have hfl4 : frameLocals Gen.tg3__accessor_span_ok.params vs 4 =
      some (.int IntTy.u64 bvLen) := rfl
  obtain ⟨s', hex, _⟩ := accessor_span_ok_correct
    (loc := frameLocals Gen.tg3__accessor_span_ok.params vs)
    (m := m) (ro := true) count off elem stride bvLen
    hfl0 hfl1 hfl2 hfl3 hfl4 hcnt hoff helem hstride hbv
  exact EvE.call (f := 43) (args := [e0, e1, e2, e3, e4])
    (vs := vs) (fn := Gen.tg3__accessor_span_ok) (s' := s')
    (EvArgs.cons h0 (EvArgs.cons h1 (EvArgs.cons h2
      (EvArgs.cons h3 (EvArgs.cons h4 EvArgs.nil)))))
    rfl rfl hex


theorem accessor_bv_ok_correct (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block) (bvbase : Loc) (bvblk : Block)
    (ap aq : Nat) (ablk : Block) (mo : Model) (a : Accessor) (cs nc : Int32)
    (h0 : loc 0 = some (.ptr mp mq)) (hm : m mp = some mblk)
    (hmblk : mq + 68 ≤ mblk.length)
    (hbvptr : 0 < mo.bufferViews.length → List.take 8 (List.drop (mq + 56) mblk) =
      encodeLE 8 (ptrPack (.ptr bvbase.b bvbase.o)))
    (hbvbase : bvbase.Ok)
    (hbvcount : List.take 4 (List.drop (mq + 64) mblk) =
      encodeLE 4 mo.bufferViews.length)
    (hbvlen : mo.bufferViews.length < 4294967296)
    (hbvs : BVArrayAt m bvbase bvblk mo.bufferViews)
    (h1 : loc 1 = some (.ptr ap aq)) (ha : m ap = some ablk)
    (haend : aq + 48 ≤ ablk.length)
    (hafield : List.take 4 (List.drop (aq + 16) ablk) =
      encodeLE 4 (GlTF.wrap32 a.bufferView))
    (habo : List.take 8 (List.drop (aq + 24) ablk) =
      encodeLE 8 a.byteOffset.toNat)
    (hacount : List.take 8 (List.drop (aq + 40) ablk) =
      encodeLE 8 a.count.toNat)
    (h2 : loc 2 = some (.int IntTy.i32 (GlTF.wrap32 cs)))
    (h3 : loc 3 = some (.int IntTy.i32 (GlTF.wrap32 nc)))
    (helemSize : i32ToU64 cs * i32ToU64 nc = Validate.elemSize a)
    (hmulLt : i32ToU64 cs * i32ToU64 nc < 18446744073709551616) :
    ∃ s', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__accessor_bv_ok.body
      (.ret (some (.int IntTy.i32
        (if Validate.accessorBVOk mo a then 1 else 0)))) s' ∧
      s'.mem = m := by
  have hbody : Gen.tg3__accessor_bv_ok.body =
    (.seq
      (.ite (.land
        (.bin .ge (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 1) 16))
          (.const (.int IntTy.i32 0)))
        (.bin .lt (some IntTy.u32)
          (.cast IntTy.u32 (.load (.int IntTy.i32) (.field (.var 1) 16)))
          (.load (.int IntTy.u32) (.field (.var 0) 64))))
        (.seq
          (.set 5 (.index (.load .ptr (.field (.var 0) 56))
            (.load (.int IntTy.i32) (.field (.var 1) 16)) 128))
          (.seq
            (.set 4 (.bin .mul (some IntTy.u64)
              (.cast IntTy.u64 (.var 2)) (.cast IntTy.u64 (.var 3))))
            (.seq
              (.set 6 (.cond (.load (.int IntTy.u32) (.field (.var 5) 40))
                (.cast IntTy.u64 (.load (.int IntTy.u32) (.field (.var 5) 40)))
                (.var 4)))
              (.ite (.un .lnot IntTy.i32 (.call 43 [
                (.load (.int IntTy.u64) (.field (.var 1) 40)),
                (.load (.int IntTy.u64) (.field (.var 1) 24)),
                (.var 4), (.var 6),
                (.load (.int IntTy.u64) (.field (.var 5) 32))]))
                (.ret (some (.const (.int IntTy.i32 0)))) .skip))))
        .skip)
      (.ret (some (.const (.int IntTy.i32 1))))) := rfl
  rw [hbody]
  let ix : Int32 := a.bufferView
  let iw : Nat := GlTF.wrap32 ix
  let goodB : Bool := decide (0 ≤ ix.toInt) && decide (iw < mo.bufferViews.length)
  have hbvLoad : EvE Gen.prog ⟨loc, m, ro⟩
      (.load (.int IntTy.i32) (.field (.var 1) 16)) (.int IntTy.i32 iw) :=
    evFieldI32 loc m ro 1 ap aq ablk h1 ha 16 iw (by omega) (t3_w32 ix)
      (by simpa [ix, iw] using hafield)
  have hge0 : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .ge (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 1) 16))
        (.const (.int IntTy.i32 0)))
      (boolVal (decide (0 ≤ ix.toInt))) := by
    have h := EvE.bin hbvLoad (EvE.const _)
      (evalBin_ge_i32_toInt iw 0 (t3_w32 ix) (by decide))
    simpa [ix, iw, toInt_i32_wrap32', toInt_i32_zero] using h
  have hcntLoad : EvE Gen.prog ⟨loc, m, ro⟩
      (.load (.int IntTy.u32) (.field (.var 0) 64))
      (.int IntTy.u32 mo.bufferViews.length) :=
    evFieldU32 loc m ro 0 mp mq mblk h0 hm 64 mo.bufferViews.length
      (by omega) hbvlen hbvcount
  have hcastIdxU32 : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u32 (.load (.int IntTy.i32) (.field (.var 1) 16)))
      (.int IntTy.u32 iw) :=
    evCastI32ToU32 loc m ro iw _ (t3_w32 ix) hbvLoad
  have hltLen : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .lt (some IntTy.u32)
        (.cast IntTy.u32 (.load (.int IntTy.i32) (.field (.var 1) 16)))
        (.load (.int IntTy.u32) (.field (.var 0) 64)))
      (boolVal (decide (iw < mo.bufferViews.length))) :=
    EvE.bin hcastIdxU32 hcntLoad
      (evalBin_lt_u32 iw mo.bufferViews.length (t3_w32 ix) hbvlen)
  have hgoodE : EvE Gen.prog ⟨loc, m, ro⟩
      (.land
        (.bin .ge (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 1) 16))
          (.const (.int IntTy.i32 0)))
        (.bin .lt (some IntTy.u32)
          (.cast IntTy.u32 (.load (.int IntTy.i32) (.field (.var 1) 16)))
          (.load (.int IntTy.u32) (.field (.var 0) 64))))
      (boolVal goodB) :=
    EvE.land_bool hge0 hltLen
  by_cases hgood : goodB = true
  · have hgoodT : truthy (boolVal goodB) = .ok true := by
      rw [truthy_boolVal]; exact congrArg Res.ok hgood
    have hnn : 0 ≤ ix.toInt := by
      unfold goodB at hgood
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgood
      exact hgood.1
    have hiwlt : iw < mo.bufferViews.length := by
      unfold goodB at hgood
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgood
      exact hgood.2
    have hiw : iw = ix.toInt.toNat := by
      have := wrap32_eq_of_nonneg ix hnn
      omega
    have hltIdx : ix.toInt.toNat < mo.bufferViews.length := by omega
    have hget : GlTF.getIdx? mo.bufferViews ix =
        some (mo.bufferViews[ix.toInt.toNat]'hltIdx) :=
      getIdx?_eq_some_of_lt mo.bufferViews ix hnn hltIdx
    have hilt : iw < mo.bufferViews.length := hiwlt
    let bv : BufferView := mo.bufferViews[iw]'hilt
    have hbvget : mo.bufferViews[ix.toInt.toNat]'hltIdx = bv := by
      congr 1; omega
    have hbase : EvE Gen.prog ⟨loc, m, ro⟩
        (.load .ptr (.field (.var 0) 56)) (.ptr bvbase.b bvbase.o) :=
      evLoadPtrQ loc m ro 0 mp mq mblk h0 hm 56 bvbase (by omega) hbvbase (hbvptr (by omega))
    have hbvblk : m bvbase.b = some bvblk := hbvs.hm
    have hset5val : EvE Gen.prog ⟨loc, m, ro⟩
        (.index (.load .ptr (.field (.var 0) 56))
          (.load (.int IntTy.i32) (.field (.var 1) 16)) 128)
        (.ptr bvbase.b (bvbase.o + iw * 128)) := by
      have hval : IntTy.toInt IntTy.i32 iw = (iw : Int) := by
        rw [toInt_i32_wrap32']
        have : (ix.toInt.toNat : Int) = ix.toInt := Int.toNat_of_nonneg hnn
        rw [hiw]; exact this.symm
      have htmp := evIndexPtrSignedExpr loc m ro bvbase.b bvbase.o bvblk
        (.load .ptr (.field (.var 0) 56))
        (.load (.int IntTy.i32) (.field (.var 1) 16))
        iw iw 128 hbase hbvLoad (t3_w32 ix) hval
        (by have := hbvs.hbnd iw hilt; omega) hbvblk
      simpa using htmp
    let l5 : Locals := loc.upd 5 (.ptr bvbase.b (bvbase.o + iw * 128))
    have hset5 : ExS Gen.prog ⟨loc, m, ro⟩
        (.set 5 (.index (.load .ptr (.field (.var 0) 56))
          (.load (.int IntTy.i32) (.field (.var 1) 16)) 128)) .normal
        ⟨l5, m, ro⟩ :=
      ExS.set (v := .ptr bvbase.b (bvbase.o + iw * 128)) hset5val
    have hl5_5 : l5 5 = some (.ptr bvbase.b (bvbase.o + iw * 128)) := Locals.upd_same loc 5 _
    have hl5_0 : l5 0 = some (.ptr mp mq) := by simp [l5, Locals.upd, h0]
    have hl5_1 : l5 1 = some (.ptr ap aq) := by simp [l5, Locals.upd, h1]
    have hl5_2 : l5 2 = some (.int IntTy.i32 (GlTF.wrap32 cs)) := by simp [l5, Locals.upd, h2]
    have hl5_3 : l5 3 = some (.int IntTy.i32 (GlTF.wrap32 nc)) := by simp [l5, Locals.upd, h3]
    have hcastCs : EvE Gen.prog ⟨l5, m, ro⟩
        (.cast IntTy.u64 (.var 2)) (.int IntTy.u64 (i32ToU64 cs)) := by
      refine EvE.cast (EvE.var (p := Gen.prog) (s := ⟨l5, m, ro⟩) (i := 2) hl5_2) ?_
      rw [evalCast_i32_u64_val, toInt_i32_wrap32']
      simp [i32ToU64]
    have hcastNc : EvE Gen.prog ⟨l5, m, ro⟩
        (.cast IntTy.u64 (.var 3)) (.int IntTy.u64 (i32ToU64 nc)) := by
      refine EvE.cast (EvE.var (p := Gen.prog) (s := ⟨l5, m, ro⟩) (i := 3) hl5_3) ?_
      rw [evalCast_i32_u64_val, toInt_i32_wrap32']
      simp [i32ToU64]
    let elem : Nat := i32ToU64 cs * i32ToU64 nc
    have hElemLt : elem < 18446744073709551616 := hmulLt
    have hmulE : EvE Gen.prog ⟨l5, m, ro⟩
        (.bin .mul (some IntTy.u64)
          (.cast IntTy.u64 (.var 2)) (.cast IntTy.u64 (.var 3)))
        (.int IntTy.u64 elem) :=
      evMulU64 l5 m ro (i32ToU64 cs) (i32ToU64 nc)
        (.cast IntTy.u64 (.var 2)) (.cast IntTy.u64 (.var 3))
        hcastCs hcastNc hmulLt
    let l4 : Locals := l5.upd 4 (.int IntTy.u64 elem)
    have hset4 : ExS Gen.prog ⟨l5, m, ro⟩
        (.set 4 (.bin .mul (some IntTy.u64)
          (.cast IntTy.u64 (.var 2)) (.cast IntTy.u64 (.var 3)))) .normal
        ⟨l4, m, ro⟩ :=
      ExS.set (v := .int IntTy.u64 elem) hmulE
    have hl4_0 : l4 0 = some (.ptr mp mq) := by simp [l4, Locals.upd, hl5_0]
    have hl4_1 : l4 1 = some (.ptr ap aq) := by simp [l4, Locals.upd, hl5_1]
    have hl4_4 : l4 4 = some (.int IntTy.u64 elem) := by simp [l4, Locals.upd]
    have hl4_5 : l4 5 = some (.ptr bvbase.b (bvbase.o + iw * 128)) := by simp [l4, Locals.upd, hl5_5]
    let s : Nat := bv.byteStride.toNat
    have hs32 : s < 4294967296 := by simpa [s] using bv.byteStride.toNat_lt
    have hstrideLoad : EvE Gen.prog ⟨l4, m, ro⟩
        (.load (.int IntTy.u32) (.field (.var 5) 40)) (.int IntTy.u32 s) :=
      evFieldU32 l4 m ro 5 bvbase.b (bvbase.o + iw * 128) bvblk hl4_5 hbvblk 40 s
        (by have := hbvs.hbnd iw hilt; omega) hs32
        (by simpa [s, bv] using hbvs.hstride iw hilt)
    let strideVal : Nat := if s != 0 then s else elem
    have hcond6E : EvE Gen.prog ⟨l4, m, ro⟩
        (.cond (.load (.int IntTy.u32) (.field (.var 5) 40))
          (.cast IntTy.u64 (.load (.int IntTy.u32) (.field (.var 5) 40)))
          (.var 4))
        (.int IntTy.u64 strideVal) := by
      by_cases hs0 : s = 0
      · have hneF : (s != 0) = false := by simp [hs0]
        have htr : truthy (.int IntTy.u32 s) = .ok false := by
          show Res.ok (s != 0) = .ok false
          rw [hneF]
        have hv := EvE.var (p := Gen.prog) (s := ⟨l4, m, ro⟩) (i := 4) hl4_4
        have h := EvE.cond (bc := false) (a := (.cast IntTy.u64 (.load (.int IntTy.u32) (.field (.var 5) 40))))
          (b := (.var 4)) hstrideLoad htr hv
        simpa [strideVal, hneF] using h
      · have hneT : (s != 0) = true := by simp [hs0]
        have htr : truthy (.int IntTy.u32 s) = .ok true := by
          show Res.ok (s != 0) = .ok true
          rw [hneT]
        have hcast : EvE Gen.prog ⟨l4, m, ro⟩
            (.cast IntTy.u64 (.load (.int IntTy.u32) (.field (.var 5) 40)))
            (.int IntTy.u64 s) :=
          evCastU32ToU64 l4 m ro s _ hs32 hstrideLoad
        have h := EvE.cond (bc := true) (a := (.cast IntTy.u64 (.load (.int IntTy.u32) (.field (.var 5) 40))))
          (b := (.var 4)) hstrideLoad htr hcast
        simpa [strideVal, hneT] using h
    let l6 : Locals := l4.upd 6 (.int IntTy.u64 strideVal)
    have hset6 : ExS Gen.prog ⟨l4, m, ro⟩
        (.set 6 (.cond (.load (.int IntTy.u32) (.field (.var 5) 40))
          (.cast IntTy.u64 (.load (.int IntTy.u32) (.field (.var 5) 40)))
          (.var 4))) .normal ⟨l6, m, ro⟩ :=
      ExS.set (v := .int IntTy.u64 strideVal) hcond6E
    have hl6_0 : l6 0 = some (.ptr mp mq) := by simp [l6, Locals.upd, hl4_0]
    have hl6_1 : l6 1 = some (.ptr ap aq) := by simp [l6, Locals.upd, hl4_1]
    have hl6_4 : l6 4 = some (.int IntTy.u64 elem) := by simp [l6, Locals.upd, hl4_4]
    have hl6_5 : l6 5 = some (.ptr bvbase.b (bvbase.o + iw * 128)) := by simp [l6, Locals.upd, hl4_5]
    have hl6_6 : l6 6 = some (.int IntTy.u64 strideVal) := by simp [l6, Locals.upd]
    have hstrideValLt : strideVal < 18446744073709551616 := by
      unfold strideVal
      split
      · exact Nat.lt_of_lt_of_le hs32 (by decide)
      · exact hElemLt
    have hcountL : EvE Gen.prog ⟨l6, m, ro⟩
        (.load (.int IntTy.u64) (.field (.var 1) 40))
        (.int IntTy.u64 a.count.toNat) :=
      evFieldU64 l6 m ro 1 ap aq ablk hl6_1 ha 40 a.count.toNat
        (by omega) (u64_toNat_lt _) hacount
    have hboL : EvE Gen.prog ⟨l6, m, ro⟩
        (.load (.int IntTy.u64) (.field (.var 1) 24))
        (.int IntTy.u64 a.byteOffset.toNat) :=
      evFieldU64 l6 m ro 1 ap aq ablk hl6_1 ha 24 a.byteOffset.toNat
        (by omega) (u64_toNat_lt _) habo
    have hbvLenL : EvE Gen.prog ⟨l6, m, ro⟩
        (.load (.int IntTy.u64) (.field (.var 5) 32))
        (.int IntTy.u64 bv.byteLength.toNat) :=
      evFieldU64 l6 m ro 5 bvbase.b (bvbase.o + iw * 128) bvblk hl6_5 hbvblk 32
        bv.byteLength.toNat (by have := hbvs.hbnd iw hilt; omega)
        (u64_toNat_lt _) (by simpa [bv] using hbvs.hlen iw hilt)
    have helemVar : EvE Gen.prog ⟨l6, m, ro⟩ (.var 4)
        (.int IntTy.u64 elem) :=
      EvE.var (p := Gen.prog) (s := ⟨l6, m, ro⟩) (i := 4) hl6_4
    have hstrideVar : EvE Gen.prog ⟨l6, m, ro⟩ (.var 6)
        (.int IntTy.u64 strideVal) :=
      EvE.var (p := Gen.prog) (s := ⟨l6, m, ro⟩) (i := 6) hl6_6
    have hspanCall : EvE Gen.prog ⟨l6, m, ro⟩
        (.call 43 [
          (.load (.int IntTy.u64) (.field (.var 1) 40)),
          (.load (.int IntTy.u64) (.field (.var 1) 24)),
          (.var 4), (.var 6),
          (.load (.int IntTy.u64) (.field (.var 5) 32))])
        (.int IntTy.i32
          (if accessorSpanSpec a.count.toNat a.byteOffset.toNat elem strideVal bv.byteLength.toNat
            then 1 else 0)) :=
      evCallSpanOk l6 m ro a.count.toNat a.byteOffset.toNat elem strideVal bv.byteLength.toNat
        _ _ _ _ _ (u64_toNat_lt _) (u64_toNat_lt _) hElemLt hstrideValLt (u64_toNat_lt _)
        hcountL hboL helemVar hstrideVar hbvLenL
    have helemEq : elem = Validate.elemSize a := helemSize
    have hstrideEq : strideVal = Validate.stride a bv := by
      have hbEq : (bv.byteStride != 0) = (s != 0) := by
        show (bv.byteStride != 0) = (bv.byteStride.toNat != 0)
        exact u32_bne_zero bv.byteStride
      unfold strideVal Validate.stride
      rw [hbEq]
      by_cases hs0 : s = 0
      · have hn : (s != 0) = false := by simp [hs0]
        rw [hn]; simp
        exact helemEq
      · have ht : (s != 0) = true := by simp [hs0]
        rw [ht]; simp [s]
    have hspanSpecEq : accessorSpanSpec a.count.toNat a.byteOffset.toNat elem strideVal bv.byteLength.toNat =
        (decide (Validate.elemSize a ≤ Validate.stride a bv) &&
         decide (Validate.span a bv < 18446744073709551616) &&
         Validate.fits a.byteOffset.toNat (Validate.span a bv) bv.byteLength.toNat) := by
      unfold accessorSpanSpec spanCalc Validate.span
      rw [helemEq, hstrideEq]
    have hspecBV : Validate.accessorBVOk mo a =
        (decide (Validate.elemSize a ≤ Validate.stride a bv) &&
         decide (Validate.span a bv < 18446744073709551616) &&
         Validate.fits a.byteOffset.toNat (Validate.span a bv) bv.byteLength.toNat) := by
      unfold Validate.accessorBVOk
      rw [hget, hbvget]
      rfl
    have hspecEq : Validate.accessorBVOk mo a =
        accessorSpanSpec a.count.toNat a.byteOffset.toNat elem strideVal bv.byteLength.toNat := by
      rw [hspecBV, ← hspanSpecEq]
    have hlnot : EvE Gen.prog ⟨l6, m, ro⟩
        (.un .lnot IntTy.i32 (.call 43 [
          (.load (.int IntTy.u64) (.field (.var 1) 40)),
          (.load (.int IntTy.u64) (.field (.var 1) 24)),
          (.var 4), (.var 6),
          (.load (.int IntTy.u64) (.field (.var 5) 32))]))
        (boolVal (!(accessorSpanSpec a.count.toNat a.byteOffset.toNat elem strideVal bv.byteLength.toNat))) :=
      evLnotBool l6 m ro _ _ (by simpa [boolVal] using hspanCall)
    by_cases hsp : accessorSpanSpec a.count.toNat a.byteOffset.toNat elem strideVal bv.byteLength.toNat = true
    · have hspN : (!(accessorSpanSpec a.count.toNat a.byteOffset.toNat elem strideVal bv.byteLength.toNat)) = false := by
        simp [hsp]
      have htr : truthy (boolVal (!(accessorSpanSpec a.count.toNat a.byteOffset.toNat elem strideVal bv.byteLength.toNat))) = .ok false := by
        simp [truthy_boolVal, hspN]
      have hskipInner : ExS Gen.prog ⟨l6, m, ro⟩
          (.ite (.un .lnot IntTy.i32 (.call 43 [
            (.load (.int IntTy.u64) (.field (.var 1) 40)),
            (.load (.int IntTy.u64) (.field (.var 1) 24)),
            (.var 4), (.var 6),
            (.load (.int IntTy.u64) (.field (.var 5) 32))]))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          .normal ⟨l6, m, ro⟩ :=
        ExS.ite (bc := false) hlnot htr ExS.skip
      have hinner : ExS Gen.prog ⟨l5, m, ro⟩
          (.seq
            (.set 4 (.bin .mul (some IntTy.u64)
              (.cast IntTy.u64 (.var 2)) (.cast IntTy.u64 (.var 3))))
            (.seq
              (.set 6 (.cond (.load (.int IntTy.u32) (.field (.var 5) 40))
                (.cast IntTy.u64 (.load (.int IntTy.u32) (.field (.var 5) 40)))
                (.var 4)))
              (.ite (.un .lnot IntTy.i32 (.call 43 [
                (.load (.int IntTy.u64) (.field (.var 1) 40)),
                (.load (.int IntTy.u64) (.field (.var 1) 24)),
                (.var 4), (.var 6),
                (.load (.int IntTy.u64) (.field (.var 5) 32))]))
                (.ret (some (.const (.int IntTy.i32 0)))) .skip)))
          .normal ⟨l6, m, ro⟩ :=
        ExS.seq hset4 (ExS.seq hset6 hskipInner)
      let innerStmt : Stmt :=
        (.seq
          (.set 5 (.index (.load .ptr (.field (.var 0) 56))
            (.load (.int IntTy.i32) (.field (.var 1) 16)) 128))
          (.seq
            (.set 4 (.bin .mul (some IntTy.u64)
              (.cast IntTy.u64 (.var 2)) (.cast IntTy.u64 (.var 3))))
            (.seq
              (.set 6 (.cond (.load (.int IntTy.u32) (.field (.var 5) 40))
                (.cast IntTy.u64 (.load (.int IntTy.u32) (.field (.var 5) 40)))
                (.var 4)))
              (.ite (.un .lnot IntTy.i32 (.call 43 [
                (.load (.int IntTy.u64) (.field (.var 1) 40)),
                (.load (.int IntTy.u64) (.field (.var 1) 24)),
                (.var 4), (.var 6),
                (.load (.int IntTy.u64) (.field (.var 5) 32))]))
                (.ret (some (.const (.int IntTy.i32 0)))) .skip))))
      have hinnerFull : ExS Gen.prog ⟨loc, m, ro⟩ innerStmt .normal ⟨l6, m, ro⟩ := by
        have h := ExS.seq hset5 hinner
        simpa [innerStmt] using h
      have houter : ExS Gen.prog ⟨loc, m, ro⟩
          (.ite (.land
            (.bin .ge (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 1) 16))
              (.const (.int IntTy.i32 0)))
            (.bin .lt (some IntTy.u32)
              (.cast IntTy.u32 (.load (.int IntTy.i32) (.field (.var 1) 16)))
              (.load (.int IntTy.u32) (.field (.var 0) 64))))
            innerStmt .skip)
          .normal ⟨l6, m, ro⟩ :=
        ExS.ite (a := innerStmt) (b := .skip) (bc := true) hgoodE hgoodT hinnerFull
      have hret1 : ExS Gen.prog ⟨l6, m, ro⟩
          (.ret (some (.const (.int IntTy.i32 1))))
          (.ret (some (.int IntTy.i32 1))) ⟨l6, m, ro⟩ :=
        ExS.ret (EvE.const (v := .int IntTy.i32 1))
      have hwhole := ExS.seq houter hret1
      have hspecTrue : Validate.accessorBVOk mo a = true := by
        rw [hspecEq]; exact hsp
      rw [show (if Validate.accessorBVOk mo a then (1 : Nat) else 0) = 1 by simp [hspecTrue]]
      refine ⟨⟨l6, m, ro⟩, ?_, rfl⟩
      simpa [innerStmt] using hwhole
    · have hspF : accessorSpanSpec a.count.toNat a.byteOffset.toNat elem strideVal bv.byteLength.toNat = false :=
        Bool.eq_false_iff.mpr hsp
      have hspN : (!(accessorSpanSpec a.count.toNat a.byteOffset.toNat elem strideVal bv.byteLength.toNat)) = true := by
        simp [hspF]
      have htr : truthy (boolVal (!(accessorSpanSpec a.count.toNat a.byteOffset.toNat elem strideVal bv.byteLength.toNat))) = .ok true := by
        simp [truthy_boolVal, hspN]
      have hret0inner : ExS Gen.prog ⟨l6, m, ro⟩
          (.ite (.un .lnot IntTy.i32 (.call 43 [
            (.load (.int IntTy.u64) (.field (.var 1) 40)),
            (.load (.int IntTy.u64) (.field (.var 1) 24)),
            (.var 4), (.var 6),
            (.load (.int IntTy.u64) (.field (.var 5) 32))]))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
          (.ret (some (.int IntTy.i32 0))) ⟨l6, m, ro⟩ :=
        ExS.ite (a := .ret (some (.const (.int IntTy.i32 0)))) (b := .skip)
          (bc := true) hlnot htr (ExS.ret (EvE.const (v := .int IntTy.i32 0)))
      have hinnerRest : ExS Gen.prog ⟨l5, m, ro⟩
          (.seq
            (.set 4 (.bin .mul (some IntTy.u64)
              (.cast IntTy.u64 (.var 2)) (.cast IntTy.u64 (.var 3))))
            (.seq
              (.set 6 (.cond (.load (.int IntTy.u32) (.field (.var 5) 40))
                (.cast IntTy.u64 (.load (.int IntTy.u32) (.field (.var 5) 40)))
                (.var 4)))
              (.ite (.un .lnot IntTy.i32 (.call 43 [
                (.load (.int IntTy.u64) (.field (.var 1) 40)),
                (.load (.int IntTy.u64) (.field (.var 1) 24)),
                (.var 4), (.var 6),
                (.load (.int IntTy.u64) (.field (.var 5) 32))]))
                (.ret (some (.const (.int IntTy.i32 0)))) .skip)))
          (.ret (some (.int IntTy.i32 0))) ⟨l6, m, ro⟩ :=
        by
          have h := ExS.seq hset4 (ExS.seq hset6 hret0inner)
          simpa using h
      let innerStmt : Stmt :=
        (.seq
          (.set 5 (.index (.load .ptr (.field (.var 0) 56))
            (.load (.int IntTy.i32) (.field (.var 1) 16)) 128))
          (.seq
            (.set 4 (.bin .mul (some IntTy.u64)
              (.cast IntTy.u64 (.var 2)) (.cast IntTy.u64 (.var 3))))
            (.seq
              (.set 6 (.cond (.load (.int IntTy.u32) (.field (.var 5) 40))
                (.cast IntTy.u64 (.load (.int IntTy.u32) (.field (.var 5) 40)))
                (.var 4)))
              (.ite (.un .lnot IntTy.i32 (.call 43 [
                (.load (.int IntTy.u64) (.field (.var 1) 40)),
                (.load (.int IntTy.u64) (.field (.var 1) 24)),
                (.var 4), (.var 6),
                (.load (.int IntTy.u64) (.field (.var 5) 32))]))
                (.ret (some (.const (.int IntTy.i32 0)))) .skip))))
      have hinnerFullRet : ExS Gen.prog ⟨loc, m, ro⟩ innerStmt
          (.ret (some (.int IntTy.i32 0))) ⟨l6, m, ro⟩ := by
        have h := ExS.seq hset5 hinnerRest
        simpa [innerStmt] using h
      have houterRet : ExS Gen.prog ⟨loc, m, ro⟩
          (.ite (.land
            (.bin .ge (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 1) 16))
              (.const (.int IntTy.i32 0)))
            (.bin .lt (some IntTy.u32)
              (.cast IntTy.u32 (.load (.int IntTy.i32) (.field (.var 1) 16)))
              (.load (.int IntTy.u32) (.field (.var 0) 64))))
            innerStmt .skip)
          (.ret (some (.int IntTy.i32 0))) ⟨l6, m, ro⟩ :=
        ExS.ite (a := innerStmt) (b := .skip) (bc := true) hgoodE hgoodT hinnerFullRet
      have hwhole := ExS.seq_ret (b := .ret (some (.const (.int IntTy.i32 1)))) houterRet
      have hspecFalse : Validate.accessorBVOk mo a = false := by
        rw [hspecEq]; exact hspF
      rw [show (if Validate.accessorBVOk mo a then (1 : Nat) else 0) = 0 by simp [hspecFalse]]
      refine ⟨⟨l6, m, ro⟩, ?_, rfl⟩
      simpa [innerStmt] using hwhole
  · have hgoodF : goodB = false := Bool.eq_false_iff.mpr hgood
    have hgoodTruth : truthy (boolVal goodB) = .ok false := by
      simp [truthy_boolVal, hgoodF]
    have hskipOuter : ExS Gen.prog ⟨loc, m, ro⟩
        (.ite (.land
          (.bin .ge (some IntTy.i32) (.load (.int IntTy.i32) (.field (.var 1) 16))
            (.const (.int IntTy.i32 0)))
          (.bin .lt (some IntTy.u32)
            (.cast IntTy.u32 (.load (.int IntTy.i32) (.field (.var 1) 16)))
            (.load (.int IntTy.u32) (.field (.var 0) 64))))
          (.seq
            (.set 5 (.index (.load .ptr (.field (.var 0) 56))
              (.load (.int IntTy.i32) (.field (.var 1) 16)) 128))
            (.seq
              (.set 4 (.bin .mul (some IntTy.u64)
                (.cast IntTy.u64 (.var 2)) (.cast IntTy.u64 (.var 3))))
              (.seq
                (.set 6 (.cond (.load (.int IntTy.u32) (.field (.var 5) 40))
                  (.cast IntTy.u64 (.load (.int IntTy.u32) (.field (.var 5) 40)))
                  (.var 4)))
                (.ite (.un .lnot IntTy.i32 (.call 43 [
                  (.load (.int IntTy.u64) (.field (.var 1) 40)),
                  (.load (.int IntTy.u64) (.field (.var 1) 24)),
                  (.var 4), (.var 6),
                  (.load (.int IntTy.u64) (.field (.var 5) 32))]))
                  (.ret (some (.const (.int IntTy.i32 0)))) .skip))))
          .skip)
        .normal ⟨loc, m, ro⟩ :=
      ExS.ite (a := _) (b := .skip) (bc := false) hgoodE hgoodTruth ExS.skip
    have hret1 : ExS Gen.prog ⟨loc, m, ro⟩
        (.ret (some (.const (.int IntTy.i32 1))))
        (.ret (some (.int IntTy.i32 1))) ⟨loc, m, ro⟩ :=
      ExS.ret (EvE.const (v := .int IntTy.i32 1))
    have hwhole := ExS.seq hskipOuter hret1
    have hspecTrue : Validate.accessorBVOk mo a = true := by
      unfold Validate.accessorBVOk
      by_cases hneg : ix.toInt < 0
      · rw [getIdx?_eq_none_of_neg mo.bufferViews ix hneg]
      · have hnn : 0 ≤ ix.toInt := by omega
        have hge : iw ≥ mo.bufferViews.length := by
          have hnotlt : ¬ iw < mo.bufferViews.length := by
            intro hlt
            have h1 : decide (0 ≤ ix.toInt) = true := decide_eq_true_eq.mpr hnn
            have h2 : decide (iw < mo.bufferViews.length) = true := decide_eq_true_eq.mpr hlt
            have : goodB = true := by simp [goodB, h1, h2]
            rw [hgoodF] at this; contradiction
          omega
        have hiw : iw = ix.toInt.toNat := by
          have := wrap32_eq_of_nonneg ix hnn
          omega
        rw [getIdx?_eq_none_of_ge mo.bufferViews ix hnn (by omega)]
    rw [show (if Validate.accessorBVOk mo a then (1 : Nat) else 0) = 1 by simp [hspecTrue]]
    refine ⟨⟨loc, m, ro⟩, ?_, rfl⟩
    exact hwhole

theorem evCallSparseCount (loc : Locals) (m : Mem) (ro : Bool)
    (sc : Int32) (count : Nat) (e0 e1 : Expr)
    (hcount : count < 18446744073709551616)
    (h0 : EvE Gen.prog ⟨loc, m, ro⟩ e0 (.int IntTy.i32 (GlTF.wrap32 sc)))
    (h1 : EvE Gen.prog ⟨loc, m, ro⟩ e1 (.int IntTy.u64 count)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.call 45 [e0, e1])
      (.int IntTy.i32 (if sparseCountSpec sc count then 1 else 0)) := by
  let vs : List Val := [.int IntTy.i32 (GlTF.wrap32 sc), .int IntTy.u64 count]
  have hfl0 : frameLocals Gen.tg3__sparse_count_ok.params vs 0 =
      some (.int IntTy.i32 (GlTF.wrap32 sc)) := rfl
  have hfl1 : frameLocals Gen.tg3__sparse_count_ok.params vs 1 =
      some (.int IntTy.u64 count) := rfl
  have hbody := sparse_count_ok_correct
    (loc := frameLocals Gen.tg3__sparse_count_ok.params vs)
    (m := m) (ro := true) sc count hfl0 hfl1 hcount
  exact EvE.call (f := 45) (args := [e0, e1]) (vs := vs)
    (fn := Gen.tg3__sparse_count_ok) (s' := _)
    (EvArgs.cons h0 (EvArgs.cons h1 EvArgs.nil)) rfl rfl hbody

theorem evCallSparseIndices (loc : Locals) (m : Mem) (ro : Bool)
    (n off len : Nat) (isz : Int32) (e0 e1 e2 e3 : Expr)
    (hn : n < 18446744073709551616) (hoff : off < 18446744073709551616)
    (hlen : len < 18446744073709551616)
    (h0 : EvE Gen.prog ⟨loc, m, ro⟩ e0 (.int IntTy.u64 n))
    (h1 : EvE Gen.prog ⟨loc, m, ro⟩ e1 (.int IntTy.i32 (GlTF.wrap32 isz)))
    (h2 : EvE Gen.prog ⟨loc, m, ro⟩ e2 (.int IntTy.u64 off))
    (h3 : EvE Gen.prog ⟨loc, m, ro⟩ e3 (.int IntTy.u64 len)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.call 46 [e0, e1, e2, e3])
      (.int IntTy.i32
        (if sparseIndicesSpec n isz off len then 1 else 0)) := by
  let vs : List Val := [.int IntTy.u64 n, .int IntTy.i32 (GlTF.wrap32 isz),
    .int IntTy.u64 off, .int IntTy.u64 len]
  have hfl0 : frameLocals Gen.tg3__sparse_indices_ok.params vs 0 =
      some (.int IntTy.u64 n) := rfl
  have hfl1 : frameLocals Gen.tg3__sparse_indices_ok.params vs 1 =
      some (.int IntTy.i32 (GlTF.wrap32 isz)) := rfl
  have hfl2 : frameLocals Gen.tg3__sparse_indices_ok.params vs 2 =
      some (.int IntTy.u64 off) := rfl
  have hfl3 : frameLocals Gen.tg3__sparse_indices_ok.params vs 3 =
      some (.int IntTy.u64 len) := rfl
  obtain ⟨s', hex, _⟩ := sparse_indices_ok_correct
    (loc := frameLocals Gen.tg3__sparse_indices_ok.params vs)
    (m := m) (ro := true) n off len isz hfl0 hfl1 hfl2 hfl3 hn hoff hlen
  exact EvE.call (f := 46) (args := [e0, e1, e2, e3]) (vs := vs)
    (fn := Gen.tg3__sparse_indices_ok) (s' := s')
    (EvArgs.cons h0 (EvArgs.cons h1 (EvArgs.cons h2 (EvArgs.cons h3 EvArgs.nil))))
    rfl rfl hex

theorem evCallSparseValues (loc : Locals) (m : Mem) (ro : Bool)
    (n elem off len : Nat) (e0 e1 e2 e3 : Expr)
    (hn : n < 18446744073709551616) (helem : elem < 18446744073709551616)
    (hoff : off < 18446744073709551616) (hlen : len < 18446744073709551616)
    (h0 : EvE Gen.prog ⟨loc, m, ro⟩ e0 (.int IntTy.u64 n))
    (h1 : EvE Gen.prog ⟨loc, m, ro⟩ e1 (.int IntTy.u64 elem))
    (h2 : EvE Gen.prog ⟨loc, m, ro⟩ e2 (.int IntTy.u64 off))
    (h3 : EvE Gen.prog ⟨loc, m, ro⟩ e3 (.int IntTy.u64 len)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.call 47 [e0, e1, e2, e3])
      (.int IntTy.i32
        (if sparseValuesSpec n elem off len then 1 else 0)) := by
  let vs : List Val := [.int IntTy.u64 n, .int IntTy.u64 elem,
    .int IntTy.u64 off, .int IntTy.u64 len]
  have hfl0 : frameLocals Gen.tg3__sparse_values_ok.params vs 0 =
      some (.int IntTy.u64 n) := rfl
  have hfl1 : frameLocals Gen.tg3__sparse_values_ok.params vs 1 =
      some (.int IntTy.u64 elem) := rfl
  have hfl2 : frameLocals Gen.tg3__sparse_values_ok.params vs 2 =
      some (.int IntTy.u64 off) := rfl
  have hfl3 : frameLocals Gen.tg3__sparse_values_ok.params vs 3 =
      some (.int IntTy.u64 len) := rfl
  obtain ⟨s', hex, _⟩ := sparse_values_ok_correct
    (loc := frameLocals Gen.tg3__sparse_values_ok.params vs)
    (m := m) (ro := true) n elem off len hfl0 hfl1 hfl2 hfl3
    hn helem hoff hlen
  exact EvE.call (f := 47) (args := [e0, e1, e2, e3]) (vs := vs)
    (fn := Gen.tg3__sparse_values_ok) (s' := s')
    (EvArgs.cons h0 (EvArgs.cons h1 (EvArgs.cons h2 (EvArgs.cons h3 EvArgs.nil))))
    rfl rfl hex

def accessorSparseSpec (m : Model) (a : Accessor) (elem : Nat) : Bool :=
  if a.sparse.isSparse = 0 then true else
  sparseCountSpec a.sparse.count a.count.toNat &&
  Validate.validSparseIndexCT a.sparse.indices.componentType &&
  (match GlTF.getIdx? m.bufferViews a.sparse.indices.bufferView with
   | none => true
   | some bv => sparseIndicesSpec (i32ToU64 a.sparse.count)
     (GlTF.componentSize a.sparse.indices.componentType)
     a.sparse.indices.byteOffset.toNat bv.byteLength.toNat) &&
  (match GlTF.getIdx? m.bufferViews a.sparse.values.bufferView with
   | none => true
   | some bv => sparseValuesSpec (i32ToU64 a.sparse.count) elem
     a.sparse.values.byteOffset.toNat bv.byteLength.toNat)

theorem wrap32_eq_zero_iff (x : Int32) : GlTF.wrap32 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply Int32.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    simpa [GlTF.wrap32] using h
  · intro h; subst h; simp [GlTF.wrap32]

theorem accessorSparseSpec_eq (mo : Model) (a : Accessor) (elem : Nat)
    (helem : elem = Validate.elemSize a) :
    accessorSparseSpec mo a elem = Validate.sparseOk mo a := by
  unfold accessorSparseSpec Validate.sparseOk
  by_cases his : a.sparse.isSparse = 0
  · have hb : (a.sparse.isSparse == 0) = true := by simp [his]
    rw [if_pos his, if_pos hb]
  · have hb : (a.sparse.isSparse == 0) = false := by simp [his]
    rw [if_neg his, if_neg (by simp [hb])]
    dsimp only
    have hsc_lt := int32_toInt_lt a.sparse.count
    have hsc_ge := int32_toInt_ge a.sparse.count
    have hltIff : decide (a.sparse.count < 0) = decide (a.sparse.count.toInt < 0) := by
      have h0t : (0 : Int32).toInt = 0 := rfl
      apply decide_eq_decide.mpr
      rw [int32_lt_iff_toInt, h0t]
    have hgtIff : decide (a.sparse.count.toInt > (a.count.toNat : Int)) =
        decide (a.sparse.count.toInt.toNat > a.count.toNat) := by
      apply decide_eq_decide.mpr
      by_cases hnn : 0 ≤ a.sparse.count.toInt
      · have hto := Int.toNat_of_nonneg hnn
        constructor <;> intro h <;> omega
      · have hto : a.sparse.count.toInt.toNat = 0 := Int.toNat_of_nonpos (by omega)
        have h1 : ¬ a.sparse.count.toInt > (a.count.toNat : Int) := by omega
        have h2 : ¬ a.sparse.count.toInt.toNat > a.count.toNat := by omega
        exact iff_of_false h1 h2
    by_cases hbad : (decide (a.sparse.count < 0) || decide (a.sparse.count.toInt > (a.count.toNat : Int))) = true
    · have hscspec : sparseCountSpec a.sparse.count a.count.toNat = false := by
        unfold sparseCountSpec
        by_cases hneg : a.sparse.count.toInt < 0
        · have h1 : decide (a.sparse.count.toInt < 0) = true := decide_eq_true_eq.mpr hneg
          simp [h1]
        · have hge : 0 ≤ a.sparse.count.toInt := by omega
          have hgt : a.sparse.count.toInt > (a.count.toNat : Int) := by
            have hltF : decide (a.sparse.count < 0) = false := by
              rw [hltIff]; exact decide_eq_false_iff_not.mpr (by omega)
            have hdisj : decide (a.sparse.count.toInt > (a.count.toNat : Int)) = true := by
              simpa [hltF] using hbad
            exact of_decide_eq_true hdisj
          have hto := Int.toNat_of_nonneg hge
          have hgtN : a.sparse.count.toInt.toNat > a.count.toNat := by omega
          have h2 : decide (i32ToU64 a.sparse.count > a.count.toNat) = true := by
            rw [i32ToU64_eq_toNat a.sparse.count hge]
            exact decide_eq_true_eq.mpr hgtN
          have hltF : decide (a.sparse.count.toInt < 0) = false := by
            exact decide_eq_false_iff_not.mpr (by omega)
          simp [hltF, h2]
      rw [if_pos hbad]
      rw [hscspec]
      simp
    · have hbadF : (decide (a.sparse.count < 0) || decide (a.sparse.count.toInt > (a.count.toNat : Int))) = false :=
        Bool.eq_false_iff.mpr hbad
      have hnegF : ¬ a.sparse.count.toInt < 0 := by
        intro hneg
        have hltT : decide (a.sparse.count < 0) = true := by
          rw [hltIff]; exact decide_eq_true_eq.mpr hneg
        have : (decide (a.sparse.count < 0) || decide (a.sparse.count.toInt > (a.count.toNat : Int))) = true := by
          simp [hltT]
        rw [hbadF] at this; contradiction
      have hge : 0 ≤ a.sparse.count.toInt := by omega
      have hgtF : ¬ a.sparse.count.toInt > (a.count.toNat : Int) := by
        intro hgt
        have hltF : decide (a.sparse.count < 0) = false := by
          rw [hltIff]; exact decide_eq_false_iff_not.mpr (by omega)
        have hgtT : decide (a.sparse.count.toInt > (a.count.toNat : Int)) = true :=
          decide_eq_true_eq.mpr hgt
        have : (decide (a.sparse.count < 0) || decide (a.sparse.count.toInt > (a.count.toNat : Int))) = true := by
          simp [hltF, hgtT]
        rw [hbadF] at this; contradiction
      have hgtNF : ¬ a.sparse.count.toInt.toNat > a.count.toNat := by
        intro hq
        exact hgtF ((decide_eq_decide.mp hgtIff).mpr hq)
      have hscspec : sparseCountSpec a.sparse.count a.count.toNat = true := by
        unfold sparseCountSpec
        have hltF : decide (a.sparse.count.toInt < 0) = false :=
          decide_eq_false_iff_not.mpr (by omega)
        have hgtRes : decide (i32ToU64 a.sparse.count > a.count.toNat) = false := by
          rw [i32ToU64_eq_toNat a.sparse.count hge]
          exact decide_eq_false_iff_not.mpr hgtNF
        simp [hltF, hgtRes]
      have hwrapClamp : i32ToU64 a.sparse.count = a.sparse.count.toNatClampNeg := by
        have h := i32ToU64_eq_toNat a.sparse.count hge
        exact h
      rw [if_neg (by simp [hbadF])]
      rw [hscspec]
      rw [hwrapClamp, helem]
      rfl


theorem accessor_sparse_ok_correct (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block) (bvbase : Loc) (bvblk : Block)
    (ap aq : Nat) (ablk : Block) (mo : Model) (a : Accessor) (elem : Nat)
    (h0 : loc 0 = some (.ptr mp mq)) (hm : m mp = some mblk)
    (hmblk : mq + 68 ≤ mblk.length)
    (hbvptr : 0 < mo.bufferViews.length → List.take 8 (List.drop (mq + 56) mblk) =
      encodeLE 8 (ptrPack (.ptr bvbase.b bvbase.o)))
    (hbvbase : bvbase.Ok)
    (hbvcount : List.take 4 (List.drop (mq + 64) mblk) =
      encodeLE 4 mo.bufferViews.length)
    (hbvlen : mo.bufferViews.length < 4294967296)
    (hbvs : BVArrayAt m bvbase bvblk mo.bufferViews)
    (h1 : loc 1 = some (.ptr ap aq)) (ha : m ap = some ablk)
    (haend : aq + 200 ≤ ablk.length)
    (hsp_is : List.take 4 (List.drop (aq + 92) ablk) =
      encodeLE 4 (GlTF.wrap32 a.sparse.isSparse))
    (hsp_count : List.take 4 (List.drop (aq + 88) ablk) =
      encodeLE 4 (GlTF.wrap32 a.sparse.count))
    (hsp_ict : List.take 4 (List.drop (aq + 108) ablk) =
      encodeLE 4 (GlTF.wrap32 a.sparse.indices.componentType))
    (hsp_ibv : List.take 4 (List.drop (aq + 104) ablk) =
      encodeLE 4 (GlTF.wrap32 a.sparse.indices.bufferView))
    (hsp_ioff : List.take 8 (List.drop (aq + 96) ablk) =
      encodeLE 8 a.sparse.indices.byteOffset.toNat)
    (hsp_vbv : List.take 4 (List.drop (aq + 184) ablk) =
      encodeLE 4 (GlTF.wrap32 a.sparse.values.bufferView))
    (hsp_voff : List.take 8 (List.drop (aq + 192) ablk) =
      encodeLE 8 a.sparse.values.byteOffset.toNat)
    (hcount : List.take 8 (List.drop (aq + 40) ablk) =
      encodeLE 8 a.count.toNat)
    (h2 : loc 2 = some (.int IntTy.u64 elem))
    (helemLt : elem < 18446744073709551616) :
    ∃ s', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__accessor_sparse_ok.body
      (.ret (some (.int IntTy.i32
        (if accessorSparseSpec mo a elem then 1 else 0)))) s' ∧
      s'.mem = m := by
  let retZero : Stmt := .ret (some (.const (.int IntTy.i32 0)))
  let retOne : Stmt := .ret (some (.const (.int IntTy.i32 1)))
  let scLoad : Expr := .load (.int IntTy.i32) (.field (.field (.var 1) 88) 0)
  let isLoad : Expr := .load (.int IntTy.i32) (.field (.field (.var 1) 88) 4)
  let ctLoad : Expr := .load (.int IntTy.i32) (.field (.field (.field (.var 1) 88) 8) 12)
  let ibvLoad : Expr := .load (.int IntTy.i32) (.field (.field (.field (.var 1) 88) 8) 8)
  let ioffLoad : Expr := .load (.int IntTy.u64) (.field (.field (.field (.var 1) 88) 8) 0)
  let vbvLoad : Expr := .load (.int IntTy.i32) (.field (.field (.field (.var 1) 88) 96) 0)
  let voffLoad : Expr := .load (.int IntTy.u64) (.field (.field (.field (.var 1) 88) 96) 8)
  let accCountLoad : Expr := .load (.int IntTy.u64) (.field (.var 1) 40)
  let modelBvPtr : Expr := .load .ptr (.field (.var 0) 56)
  let modelBvCount : Expr := .load (.int IntTy.u32) (.field (.var 0) 64)
  let c47Ite : Stmt :=
    (.ite (.un .lnot IntTy.i32 (.call 47 [
      (.var 3), (.var 2), voffLoad,
      (.load (.int IntTy.u64) (.field (.var 6) 32))]))
      retZero .skip)
  let valBlock : Stmt := (.seq (.set 6 (.index modelBvPtr vbvLoad 128)) c47Ite)
  let valGoodExpr : Expr :=
    (.land (.bin .ge (some IntTy.i32) vbvLoad (.const (.int IntTy.i32 0)))
      (.bin .lt (some IntTy.u32) (.cast IntTy.u32 vbvLoad) modelBvCount))
  let valIte : Stmt := (.ite valGoodExpr valBlock .skip)
  let c46Ite : Stmt :=
    (.ite (.un .lnot IntTy.i32 (.call 46 [
      (.var 3), (.var 5), ioffLoad,
      (.load (.int IntTy.u64) (.field (.var 4) 32))]))
      retZero .skip)
  let indBlock : Stmt :=
    (.seq (.set 4 (.index modelBvPtr ibvLoad 128))
      (.seq (.set 5 (.call 11 [ctLoad])) c46Ite))
  let indGoodExpr : Expr :=
    (.land (.bin .ge (some IntTy.i32) ibvLoad (.const (.int IntTy.i32 0)))
      (.bin .lt (some IntTy.u32) (.cast IntTy.u32 ibvLoad) modelBvCount))
  let indIte : Stmt := (.ite indGoodExpr indBlock .skip)
  let c22Ite : Stmt :=
    (.ite (.un .lnot IntTy.i32 (.call 22 [ctLoad])) retZero .skip)
  let set3Stmt : Stmt :=
    (.set 3 (.cast IntTy.u64 scLoad))
  let c45Ite : Stmt :=
    (.ite (.un .lnot IntTy.i32 (.call 45 [scLoad, accCountLoad])) retZero .skip)
  let restA : Stmt := (.seq set3Stmt (.seq c22Ite (.seq indIte valIte)))
  let innerStmt : Stmt := (.seq c45Ite restA)
  have hbody : Gen.tg3__accessor_sparse_ok.body =
    (.seq (.ite isLoad innerStmt .skip) retOne) := by
    dsimp [innerStmt, c45Ite, retZero, retOne, isLoad, set3Stmt, restA,
      c22Ite, indIte, indGoodExpr, indBlock, c46Ite, valIte, valGoodExpr,
      valBlock, c47Ite, scLoad, ctLoad, ibvLoad, ioffLoad, vbvLoad, voffLoad,
      accCountLoad, modelBvPtr, modelBvCount]
    rfl
  rw [hbody]
  -- value block works from any state preserving locals 0..3
  let nVal : Nat := i32ToU64 a.sparse.count
  let valCond : Bool :=
    match GlTF.getIdx? mo.bufferViews a.sparse.values.bufferView with
    | none => true
    | some bv => sparseValuesSpec nVal elem a.sparse.values.byteOffset.toNat bv.byteLength.toNat
  have hvalCount : EvE Gen.prog ⟨loc, m, ro⟩ modelBvCount
      (.int IntTy.u32 mo.bufferViews.length) :=
    evFieldU32 loc m ro 0 mp mq mblk h0 hm 64 mo.bufferViews.length
      (by omega) hbvlen hbvcount
  have hbvblk : m bvbase.b = some bvblk := hbvs.hm
  have valPart : ∀ (st : Locals),
      st 0 = some (.ptr mp mq) -> st 1 = some (.ptr ap aq) ->
      st 2 = some (.int IntTy.u64 elem) -> st 3 = some (.int IntTy.u64 nVal) ->
      ((valCond = true ->
        ∃ st', ExS Gen.prog ⟨st, m, ro⟩ valIte .normal st' ∧ st'.mem = m) ∧
       (valCond = false ->
        ∃ st', ExS Gen.prog ⟨st, m, ro⟩ valIte
          (.ret (some (.int IntTy.i32 0))) st' ∧ st'.mem = m)) := by
    intro st hst0 hst1 hst2 hst3
    let ixv : Int32 := a.sparse.values.bufferView
    let iwv : Nat := GlTF.wrap32 ixv
    let vgood : Bool := decide (0 ≤ ixv.toInt) && decide (iwv < mo.bufferViews.length)
    have hvbvLoad : EvE Gen.prog ⟨st, m, ro⟩ vbvLoad (.int IntTy.i32 iwv) :=
      evField3Load st m ro 1 ap aq ablk hst1 ha 88 96 0 IntTy.i32 4 iwv
        rfl (by omega) (t3_w32 ixv) (by simpa [ixv, iwv] using hsp_vbv)
    have hge : EvE Gen.prog ⟨st, m, ro⟩
        (.bin .ge (some IntTy.i32) vbvLoad (.const (.int IntTy.i32 0)))
        (boolVal (decide (0 ≤ ixv.toInt))) := by
      have h := EvE.bin hvbvLoad (EvE.const _)
        (evalBin_ge_i32_toInt iwv 0 (t3_w32 ixv) (by decide))
      simpa [ixv, iwv, toInt_i32_wrap32', toInt_i32_zero] using h
    have hcountSt : EvE Gen.prog ⟨st, m, ro⟩ modelBvCount
        (.int IntTy.u32 mo.bufferViews.length) :=
      evFieldU32 st m ro 0 mp mq mblk hst0 hm 64 mo.bufferViews.length
        (by omega) hbvlen hbvcount
    have hcast : EvE Gen.prog ⟨st, m, ro⟩ (.cast IntTy.u32 vbvLoad)
        (.int IntTy.u32 iwv) :=
      evCastI32ToU32 st m ro iwv _ (t3_w32 ixv) hvbvLoad
    have hlt : EvE Gen.prog ⟨st, m, ro⟩
        (.bin .lt (some IntTy.u32) (.cast IntTy.u32 vbvLoad) modelBvCount)
        (boolVal (decide (iwv < mo.bufferViews.length))) :=
      EvE.bin hcast hcountSt
        (evalBin_lt_u32 iwv mo.bufferViews.length (t3_w32 ixv) hbvlen)
    have hvgoodE : EvE Gen.prog ⟨st, m, ro⟩ valGoodExpr (boolVal vgood) :=
      EvE.land_bool hge hlt
    by_cases hvg : vgood = true
    · have hvgT : truthy (boolVal vgood) = .ok true := by
        rw [truthy_boolVal]; exact congrArg Res.ok hvg
      have hnn : 0 ≤ ixv.toInt := by
        unfold vgood at hvg; simp only [Bool.and_eq_true, decide_eq_true_eq] at hvg; exact hvg.1
      have hiwlt : iwv < mo.bufferViews.length := by
        unfold vgood at hvg; simp only [Bool.and_eq_true, decide_eq_true_eq] at hvg; exact hvg.2
      have hiw : iwv = ixv.toInt.toNat := by
        have := wrap32_eq_of_nonneg ixv hnn; omega
      have hltIdx : ixv.toInt.toNat < mo.bufferViews.length := by omega
      have hget : GlTF.getIdx? mo.bufferViews ixv =
          some (mo.bufferViews[ixv.toInt.toNat]'hltIdx) :=
        getIdx?_eq_some_of_lt mo.bufferViews ixv hnn hltIdx
      have hilt : iwv < mo.bufferViews.length := hiwlt
      let bvv : BufferView := mo.bufferViews[iwv]'hilt
      have hbvget : mo.bufferViews[ixv.toInt.toNat]'hltIdx = bvv := by congr 1; omega
      have hptrSt : EvE Gen.prog ⟨st, m, ro⟩ modelBvPtr (.ptr bvbase.b bvbase.o) :=
        evLoadPtrQ st m ro 0 mp mq mblk hst0 hm 56 bvbase (by omega) hbvbase (hbvptr (by omega))
      have hset6val : EvE Gen.prog ⟨st, m, ro⟩
          (.index modelBvPtr vbvLoad 128) (.ptr bvbase.b (bvbase.o + iwv * 128)) := by
        have hvali : IntTy.toInt IntTy.i32 iwv = (iwv : Int) := by
          rw [toInt_i32_wrap32']
          have : (ixv.toInt.toNat : Int) = ixv.toInt := Int.toNat_of_nonneg hnn
          rw [hiw]; exact this.symm
        have htmp := evIndexPtrSignedExpr st m ro bvbase.b bvbase.o bvblk modelBvPtr vbvLoad
          iwv iwv 128 hptrSt hvbvLoad (t3_w32 ixv) hvali
          (by have := hbvs.hbnd iwv hilt; omega) hbvblk
        simpa using htmp
      let l6v : Locals := st.upd 6 (.ptr bvbase.b (bvbase.o + iwv * 128))
      have hset6 : ExS Gen.prog ⟨st, m, ro⟩
          (.set 6 (.index modelBvPtr vbvLoad 128)) .normal
          ⟨l6v, m, ro⟩ :=
        ExS.set (v := .ptr bvbase.b (bvbase.o + iwv * 128)) hset6val
      have hl6v_0 : l6v 0 = some (.ptr mp mq) := by simp [l6v, Locals.upd, hst0]
      have hl6v_1 : l6v 1 = some (.ptr ap aq) := by simp [l6v, Locals.upd, hst1]
      have hl6v_2 : l6v 2 = some (.int IntTy.u64 elem) := by simp [l6v, Locals.upd, hst2]
      have hl6v_3 : l6v 3 = some (.int IntTy.u64 nVal) := by simp [l6v, Locals.upd, hst3]
      have hl6v_6 : l6v 6 = some (.ptr bvbase.b (bvbase.o + iwv * 128)) := by simp [l6v, Locals.upd]
      have hvoff : EvE Gen.prog ⟨l6v, m, ro⟩ voffLoad
          (.int IntTy.u64 a.sparse.values.byteOffset.toNat) :=
        evField3Load l6v m ro 1 ap aq ablk hl6v_1 ha 88 96 8 IntTy.u64 8
          a.sparse.values.byteOffset.toNat rfl (by omega) (u64_toNat_lt _) hsp_voff
      have hvlen : EvE Gen.prog ⟨l6v, m, ro⟩
          (.load (.int IntTy.u64) (.field (.var 6) 32))
          (.int IntTy.u64 bvv.byteLength.toNat) :=
        evFieldU64 l6v m ro 6 bvbase.b (bvbase.o + iwv * 128) bvblk hl6v_6 hbvblk 32
          bvv.byteLength.toNat (by have := hbvs.hbnd iwv hilt; omega)
          (u64_toNat_lt _) (by simpa [bvv] using hbvs.hlen iwv hilt)
      have hcall47 : EvE Gen.prog ⟨l6v, m, ro⟩
          (.call 47 [(.var 3), (.var 2), voffLoad,
            (.load (.int IntTy.u64) (.field (.var 6) 32))])
          (.int IntTy.i32 (if sparseValuesSpec nVal elem
            a.sparse.values.byteOffset.toNat bvv.byteLength.toNat then 1 else 0)) :=
        evCallSparseValues l6v m ro nVal elem a.sparse.values.byteOffset.toNat
          bvv.byteLength.toNat _ _ _ _ (i32ToU64_lt _) helemLt
          (u64_toNat_lt _) (u64_toNat_lt _)
          (EvE.var (p := Gen.prog) (s := ⟨l6v, m, ro⟩) (i := 3) hl6v_3)
          (EvE.var (p := Gen.prog) (s := ⟨l6v, m, ro⟩) (i := 2) hl6v_2)
          hvoff hvlen
      have hlnot47 : EvE Gen.prog ⟨l6v, m, ro⟩
          (.un .lnot IntTy.i32 (.call 47 [(.var 3), (.var 2), voffLoad,
            (.load (.int IntTy.u64) (.field (.var 6) 32))]))
          (boolVal (!(sparseValuesSpec nVal elem
            a.sparse.values.byteOffset.toNat bvv.byteLength.toNat))) :=
        evLnotBool l6v m ro _ _ (by simpa [boolVal] using hcall47)
      by_cases hspv : sparseValuesSpec nVal elem
          a.sparse.values.byteOffset.toNat bvv.byteLength.toNat = true
      · have hspvT : truthy (boolVal (!(sparseValuesSpec nVal elem
            a.sparse.values.byteOffset.toNat bvv.byteLength.toNat))) = .ok false := by
          simp [truthy_boolVal, hspv]
        have hskip47 : ExS Gen.prog ⟨l6v, m, ro⟩ c47Ite .normal ⟨l6v, m, ro⟩ :=
          ExS.ite (a := retZero) (b := .skip) (bc := false) hlnot47 hspvT ExS.skip
        have hblock : ExS Gen.prog ⟨st, m, ro⟩ valBlock .normal ⟨l6v, m, ro⟩ := by
          have h := ExS.seq hset6 hskip47
          simpa [valBlock] using h
        have hite : ExS Gen.prog ⟨st, m, ro⟩ valIte .normal ⟨l6v, m, ro⟩ :=
          ExS.ite (a := valBlock) (b := .skip) (bc := true) hvgoodE hvgT hblock
        constructor
        · intro _
          refine ⟨⟨l6v, m, ro⟩, ?_, rfl⟩
          simpa [valIte, valBlock, c47Ite] using hite
        · intro hfalse
          exfalso
          have hcond : valCond = true := by
            unfold valCond; rw [hget, hbvget]; exact hspv
          rw [hcond] at hfalse; contradiction
      · have hspvF : sparseValuesSpec nVal elem
            a.sparse.values.byteOffset.toNat bvv.byteLength.toNat = false :=
          Bool.eq_false_iff.mpr hspv
        have hspvT : truthy (boolVal (!(sparseValuesSpec nVal elem
            a.sparse.values.byteOffset.toNat bvv.byteLength.toNat))) = .ok true := by
          simp [truthy_boolVal, hspvF]
        have hret47 : ExS Gen.prog ⟨l6v, m, ro⟩ c47Ite
            (.ret (some (.int IntTy.i32 0))) ⟨l6v, m, ro⟩ :=
          ExS.ite (a := retZero) (b := .skip) (bc := true) hlnot47 hspvT
            (ExS.ret (EvE.const (v := .int IntTy.i32 0)))
        have hblock : ExS Gen.prog ⟨st, m, ro⟩ valBlock
            (.ret (some (.int IntTy.i32 0))) ⟨l6v, m, ro⟩ := by
          have h := ExS.seq hset6 hret47
          simpa [valBlock] using h
        have hite : ExS Gen.prog ⟨st, m, ro⟩ valIte
            (.ret (some (.int IntTy.i32 0))) ⟨l6v, m, ro⟩ :=
          ExS.ite (a := valBlock) (b := .skip) (bc := true) hvgoodE hvgT hblock
        constructor
        · intro htrue
          exfalso
          have hcond : valCond = false := by
            unfold valCond; rw [hget, hbvget]; exact hspvF
          rw [hcond] at htrue; contradiction
        · intro _
          refine ⟨⟨l6v, m, ro⟩, ?_, rfl⟩
          simpa [valIte, valBlock, c47Ite] using hite
    · have hvgF : vgood = false := Bool.eq_false_iff.mpr hvg
      have hvgTruth : truthy (boolVal vgood) = .ok false := by
        simp [truthy_boolVal, hvgF]
      have hskip : ExS Gen.prog ⟨st, m, ro⟩ valIte .normal ⟨st, m, ro⟩ :=
        ExS.ite (a := valBlock) (b := .skip) (bc := false) hvgoodE hvgTruth ExS.skip
      have hcondTrue : valCond = true := by
        unfold valCond
        by_cases hneg : ixv.toInt < 0
        · rw [getIdx?_eq_none_of_neg mo.bufferViews ixv hneg]
        · have hnn : 0 ≤ ixv.toInt := by omega
          have hgeLen : iwv ≥ mo.bufferViews.length := by
            have hnot : ¬ iwv < mo.bufferViews.length := by
              intro hlt
              have h1 : decide (0 ≤ ixv.toInt) = true := decide_eq_true_eq.mpr hnn
              have h2 : decide (iwv < mo.bufferViews.length) = true := decide_eq_true_eq.mpr hlt
              have : vgood = true := by simp [vgood, h1, h2]
              rw [hvgF] at this; contradiction
            omega
          have hiw : iwv = ixv.toInt.toNat := by
            have := wrap32_eq_of_nonneg ixv hnn; omega
          rw [getIdx?_eq_none_of_ge mo.bufferViews ixv hnn (by omega)]
      constructor
      · intro _
        refine ⟨⟨st, m, ro⟩, ?_, rfl⟩
        simpa [valIte] using hskip
      · intro hfalse
        rw [hcondTrue] at hfalse; contradiction
  -- Build main inner proof
  let ixI : Int32 := a.sparse.indices.bufferView
  let iwI : Nat := GlTF.wrap32 ixI
  let igood : Bool := decide (0 ≤ ixI.toInt) && decide (iwI < mo.bufferViews.length)
  let nI : Nat := i32ToU64 a.sparse.count
  -- field load events at arbitrary state preserving 0,1,2,3
  have idxGoodE : ∀ (st : Locals),
      st 0 = some (.ptr mp mq) -> st 1 = some (.ptr ap aq) ->
      EvE Gen.prog ⟨st, m, ro⟩ indGoodExpr (boolVal igood) := by
    intro st hst0 hst1
    have hload : EvE Gen.prog ⟨st, m, ro⟩ ibvLoad (.int IntTy.i32 iwI) :=
      evField3Load st m ro 1 ap aq ablk hst1 ha 88 8 8 IntTy.i32 4 iwI
        rfl (by omega) (t3_w32 ixI) (by simpa [ixI, iwI] using hsp_ibv)
    have hge : EvE Gen.prog ⟨st, m, ro⟩
        (.bin .ge (some IntTy.i32) ibvLoad (.const (.int IntTy.i32 0)))
        (boolVal (decide (0 ≤ ixI.toInt))) := by
      have h := EvE.bin hload (EvE.const _)
        (evalBin_ge_i32_toInt iwI 0 (t3_w32 ixI) (by decide))
      simpa [ixI, iwI, toInt_i32_wrap32', toInt_i32_zero] using h
    have hcnt : EvE Gen.prog ⟨st, m, ro⟩ modelBvCount
        (.int IntTy.u32 mo.bufferViews.length) :=
      evFieldU32 st m ro 0 mp mq mblk hst0 hm 64 mo.bufferViews.length
        (by omega) hbvlen hbvcount
    have hcast : EvE Gen.prog ⟨st, m, ro⟩ (.cast IntTy.u32 ibvLoad)
        (.int IntTy.u32 iwI) := evCastI32ToU32 st m ro iwI _ (t3_w32 ixI) hload
    have hlt : EvE Gen.prog ⟨st, m, ro⟩
        (.bin .lt (some IntTy.u32) (.cast IntTy.u32 ibvLoad) modelBvCount)
        (boolVal (decide (iwI < mo.bufferViews.length))) :=
      EvE.bin hcast hcnt
        (evalBin_lt_u32 iwI mo.bufferViews.length (t3_w32 ixI) hbvlen)
    exact EvE.land_bool hge hlt
  have hloadIs : EvE Gen.prog ⟨loc, m, ro⟩ isLoad
      (.int IntTy.i32 (GlTF.wrap32 a.sparse.isSparse)) :=
    evField2Load loc m ro 1 ap aq ablk h1 ha 88 4 IntTy.i32 4
      (GlTF.wrap32 a.sparse.isSparse) rfl (by omega)
      (t3_w32 a.sparse.isSparse) hsp_is
  by_cases his0 : a.sparse.isSparse = 0
  · have hwz : GlTF.wrap32 a.sparse.isSparse = 0 :=
      (wrap32_eq_zero_iff _).mpr his0
    have htruth : truthy (.int IntTy.i32 (GlTF.wrap32 a.sparse.isSparse)) = .ok false := by
      show Res.ok (GlTF.wrap32 a.sparse.isSparse != 0) = .ok false
      simp [hwz]
    have hskip : ExS Gen.prog ⟨loc, m, ro⟩
        (.ite isLoad innerStmt .skip) .normal ⟨loc, m, ro⟩ :=
      ExS.ite (a := innerStmt) (b := .skip) (bc := false) hloadIs htruth ExS.skip
    have hret : ExS Gen.prog ⟨loc, m, ro⟩ retOne
        (.ret (some (.int IntTy.i32 1))) ⟨loc, m, ro⟩ :=
      ExS.ret (EvE.const (v := .int IntTy.i32 1))
    have hwhole : ExS Gen.prog ⟨loc, m, ro⟩
        (.seq (.ite isLoad innerStmt .skip) retOne)
        (.ret (some (.int IntTy.i32 1))) ⟨loc, m, ro⟩ :=
      ExS.seq hskip hret
    have hsp : accessorSparseSpec mo a elem = true := by
      unfold accessorSparseSpec; rw [if_pos his0]
    rw [show (if accessorSparseSpec mo a elem then (1 : Nat) else 0) = 1 by simp [hsp]]
    refine ⟨⟨loc, m, ro⟩, ?_, rfl⟩
    simpa [innerStmt, isLoad, retOne] using hwhole
  · have hwne : (GlTF.wrap32 a.sparse.isSparse != 0) = true := by
      have hne : GlTF.wrap32 a.sparse.isSparse ≠ 0 := by
        intro h; exact his0 ((wrap32_eq_zero_iff _).mp h)
      simp [hne]
    have htruthIs : truthy (.int IntTy.i32 (GlTF.wrap32 a.sparse.isSparse)) = .ok true := by
      show Res.ok (GlTF.wrap32 a.sparse.isSparse != 0) = .ok true
      simp [hwne]
    have wrapRet0 : ∀ (st : State),
        st.mem = m ->
        ExS Gen.prog ⟨loc, m, ro⟩ innerStmt (.ret (some (.int IntTy.i32 0))) st ->
        ∃ s', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__accessor_sparse_ok.body
          (.ret (some (.int IntTy.i32 0))) s' ∧ s'.mem = m := by
      intro st hstm hinner
      have houter : ExS Gen.prog ⟨loc, m, ro⟩
          (.ite isLoad innerStmt .skip) (.ret (some (.int IntTy.i32 0))) st :=
        ExS.ite (a := innerStmt) (b := .skip) (bc := true) hloadIs htruthIs hinner
      have hwhole := ExS.seq_ret (b := retOne) houter
      exact ⟨st, hwhole, hstm⟩
    have wrapNorm : ∀ (st : State),
        st.mem = m ->
        ExS Gen.prog ⟨loc, m, ro⟩ innerStmt .normal st ->
        ∃ s', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__accessor_sparse_ok.body
          (.ret (some (.int IntTy.i32 1))) s' ∧ s'.mem = m := by
      intro st hstm hinner
      have houter : ExS Gen.prog ⟨loc, m, ro⟩
          (.ite isLoad innerStmt .skip) .normal st :=
        ExS.ite (a := innerStmt) (b := .skip) (bc := true) hloadIs htruthIs hinner
      have hret : ExS Gen.prog st retOne (.ret (some (.int IntTy.i32 1))) st :=
        ExS.ret (EvE.const (v := .int IntTy.i32 1))
      have hwhole := ExS.seq houter hret
      exact ⟨st, hwhole, hstm⟩
    have hspecExpand : accessorSparseSpec mo a elem =
        (sparseCountSpec a.sparse.count a.count.toNat &&
        Validate.validSparseIndexCT a.sparse.indices.componentType &&
        (match GlTF.getIdx? mo.bufferViews a.sparse.indices.bufferView with
         | none => true
         | some bv => sparseIndicesSpec nVal
           (GlTF.componentSize a.sparse.indices.componentType)
           a.sparse.indices.byteOffset.toNat bv.byteLength.toNat) &&
        valCond) := by
      unfold accessorSparseSpec valCond
      rw [if_neg his0]
    have hscLoad : EvE Gen.prog ⟨loc, m, ro⟩ scLoad
        (.int IntTy.i32 (GlTF.wrap32 a.sparse.count)) :=
      evField2Load loc m ro 1 ap aq ablk h1 ha 88 0 IntTy.i32 4
        (GlTF.wrap32 a.sparse.count) rfl (by omega)
        (t3_w32 a.sparse.count) hsp_count
    have haccCount : EvE Gen.prog ⟨loc, m, ro⟩ accCountLoad
        (.int IntTy.u64 a.count.toNat) :=
      evFieldU64 loc m ro 1 ap aq ablk h1 ha 40 a.count.toNat
        (by omega) (u64_toNat_lt _) hcount
    have hcall45 : EvE Gen.prog ⟨loc, m, ro⟩
        (.call 45 [scLoad, accCountLoad])
        (.int IntTy.i32
          (if sparseCountSpec a.sparse.count a.count.toNat then 1 else 0)) :=
      evCallSparseCount loc m ro a.sparse.count a.count.toNat scLoad accCountLoad
        (u64_toNat_lt _) hscLoad haccCount
    have hlnot45 : EvE Gen.prog ⟨loc, m, ro⟩
        (.un .lnot IntTy.i32 (.call 45 [scLoad, accCountLoad]))
        (boolVal (!(sparseCountSpec a.sparse.count a.count.toNat))) :=
      evLnotBool loc m ro _ _ (by simpa [boolVal] using hcall45)
    by_cases h45 : sparseCountSpec a.sparse.count a.count.toNat = true
    · have h45F : (!(sparseCountSpec a.sparse.count a.count.toNat)) = false := by
        simp [h45]
      have htr : truthy (boolVal (!(sparseCountSpec a.sparse.count a.count.toNat))) = .ok false := by
        simp [truthy_boolVal, h45F]
      have hskip45 : ExS Gen.prog ⟨loc, m, ro⟩ c45Ite .normal ⟨loc, m, ro⟩ :=
        ExS.ite (a := retZero) (b := .skip) (bc := false) hlnot45 htr ExS.skip
      have hcastSc : EvE Gen.prog ⟨loc, m, ro⟩ (.cast IntTy.u64 scLoad)
          (.int IntTy.u64 nVal) := by
        refine EvE.cast hscLoad ?_
        rw [evalCast_i32_u64_val, toInt_i32_wrap32']
        simp [nVal, i32ToU64]
      let l3 : Locals := loc.upd 3 (.int IntTy.u64 nVal)
      have hset3 : ExS Gen.prog ⟨loc, m, ro⟩ set3Stmt .normal ⟨l3, m, ro⟩ :=
        ExS.set (i := 3) (v := .int IntTy.u64 nVal) hcastSc
      have hl3_0 : l3 0 = some (.ptr mp mq) := by simp [l3, Locals.upd, h0]
      have hl3_1 : l3 1 = some (.ptr ap aq) := by simp [l3, Locals.upd, h1]
      have hl3_2 : l3 2 = some (.int IntTy.u64 elem) := by simp [l3, Locals.upd, h2]
      have hl3_3 : l3 3 = some (.int IntTy.u64 nVal) := by simp [l3, Locals.upd]
      have hctLoad3 : EvE Gen.prog ⟨l3, m, ro⟩ ctLoad
          (.int IntTy.i32 (GlTF.wrap32 a.sparse.indices.componentType)) :=
        evField3Load l3 m ro 1 ap aq ablk hl3_1 ha 88 8 12 IntTy.i32 4
          (GlTF.wrap32 a.sparse.indices.componentType) rfl (by omega)
          (t3_w32 a.sparse.indices.componentType) hsp_ict
      have hcall22 : EvE Gen.prog ⟨l3, m, ro⟩ (.call 22 [ctLoad])
          (.int IntTy.i32 (if Validate.validSparseIndexCT a.sparse.indices.componentType
            then 1 else 0)) :=
        evCallCtSparse l3 m ro ctLoad a.sparse.indices.componentType hctLoad3
      have hlnot22 : EvE Gen.prog ⟨l3, m, ro⟩
          (.un .lnot IntTy.i32 (.call 22 [ctLoad]))
          (boolVal (!(Validate.validSparseIndexCT a.sparse.indices.componentType))) :=
        evLnotBool l3 m ro _ _ (by simpa [boolVal] using hcall22)
      by_cases h22 : Validate.validSparseIndexCT a.sparse.indices.componentType = true
      · have h22F : (!(Validate.validSparseIndexCT a.sparse.indices.componentType)) = false := by
          simp [h22]
        have htr22 : truthy (boolVal (!(Validate.validSparseIndexCT a.sparse.indices.componentType))) = .ok false := by
          simp [truthy_boolVal, h22F]
        have hskip22 : ExS Gen.prog ⟨l3, m, ro⟩ c22Ite .normal ⟨l3, m, ro⟩ :=
          ExS.ite (a := retZero) (b := .skip) (bc := false) hlnot22 htr22 ExS.skip
        have higoodE := idxGoodE l3 hl3_0 hl3_1
        by_cases higood : igood = true
        · have hgoodT : truthy (boolVal igood) = .ok true := by
            rw [truthy_boolVal]; exact congrArg Res.ok higood
          have hnn : 0 ≤ ixI.toInt := by
            unfold igood at higood; simp only [Bool.and_eq_true, decide_eq_true_eq] at higood; exact higood.1
          have hiwlt : iwI < mo.bufferViews.length := by
            unfold igood at higood; simp only [Bool.and_eq_true, decide_eq_true_eq] at higood; exact higood.2
          have hiw : iwI = ixI.toInt.toNat := by
            have := wrap32_eq_of_nonneg ixI hnn; omega
          have hltIdx : ixI.toInt.toNat < mo.bufferViews.length := by omega
          have hgetI : GlTF.getIdx? mo.bufferViews ixI =
              some (mo.bufferViews[ixI.toInt.toNat]'hltIdx) :=
            getIdx?_eq_some_of_lt mo.bufferViews ixI hnn hltIdx
          have hilt : iwI < mo.bufferViews.length := hiwlt
          let bvI : BufferView := mo.bufferViews[iwI]'hilt
          have hbvgetI : mo.bufferViews[ixI.toInt.toNat]'hltIdx = bvI := by congr 1; omega
          have hgetIbv : GlTF.getIdx? mo.bufferViews a.sparse.indices.bufferView = some bvI := by
            have h := hgetI
            rw [hbvgetI] at h
            simpa [ixI] using h
          have hptr3 : EvE Gen.prog ⟨l3, m, ro⟩ modelBvPtr (.ptr bvbase.b bvbase.o) :=
            evLoadPtrQ l3 m ro 0 mp mq mblk hl3_0 hm 56 bvbase (by omega) hbvbase (hbvptr (by omega))
          have hibvLoad3 : EvE Gen.prog ⟨l3, m, ro⟩ ibvLoad (.int IntTy.i32 iwI) :=
            evField3Load l3 m ro 1 ap aq ablk hl3_1 ha 88 8 8 IntTy.i32 4 iwI
              rfl (by omega) (t3_w32 ixI) (by simpa [ixI, iwI] using hsp_ibv)
          have hset4val : EvE Gen.prog ⟨l3, m, ro⟩
              (.index modelBvPtr ibvLoad 128) (.ptr bvbase.b (bvbase.o + iwI * 128)) := by
            have hvali : IntTy.toInt IntTy.i32 iwI = (iwI : Int) := by
              rw [toInt_i32_wrap32']
              have : (ixI.toInt.toNat : Int) = ixI.toInt := Int.toNat_of_nonneg hnn
              rw [hiw]; exact this.symm
            have htmp := evIndexPtrSignedExpr l3 m ro bvbase.b bvbase.o bvblk modelBvPtr ibvLoad
              iwI iwI 128 hptr3 hibvLoad3 (t3_w32 ixI) hvali
              (by have := hbvs.hbnd iwI hilt; omega) hbvblk
            simpa using htmp
          let l4 : Locals := l3.upd 4 (.ptr bvbase.b (bvbase.o + iwI * 128))
          have hset4 : ExS Gen.prog ⟨l3, m, ro⟩
              (.set 4 (.index modelBvPtr ibvLoad 128)) .normal ⟨l4, m, ro⟩ :=
            ExS.set (v := .ptr bvbase.b (bvbase.o + iwI * 128)) hset4val
          have hl4_0 : l4 0 = some (.ptr mp mq) := by simp [l4, Locals.upd, hl3_0]
          have hl4_1 : l4 1 = some (.ptr ap aq) := by simp [l4, Locals.upd, hl3_1]
          have hl4_2 : l4 2 = some (.int IntTy.u64 elem) := by simp [l4, Locals.upd, hl3_2]
          have hl4_3 : l4 3 = some (.int IntTy.u64 nVal) := by simp [l4, Locals.upd, hl3_3]
          have hl4_4 : l4 4 = some (.ptr bvbase.b (bvbase.o + iwI * 128)) := by simp [l4, Locals.upd]
          have hctLoad4 : EvE Gen.prog ⟨l4, m, ro⟩ ctLoad
              (.int IntTy.i32 (GlTF.wrap32 a.sparse.indices.componentType)) :=
            evField3Load l4 m ro 1 ap aq ablk hl4_1 ha 88 8 12 IntTy.i32 4
              (GlTF.wrap32 a.sparse.indices.componentType) rfl (by omega)
              (t3_w32 a.sparse.indices.componentType) hsp_ict
          let isz : Int32 := GlTF.componentSize a.sparse.indices.componentType
          have hiszLoad : EvE Gen.prog ⟨l4, m, ro⟩ (.call 11 [ctLoad])
              (.int IntTy.i32 (GlTF.wrap32 isz)) :=
            evCallComponentSizeExpr l4 m ro ctLoad a.sparse.indices.componentType hctLoad4
          let l5 : Locals := l4.upd 5 (.int IntTy.i32 (GlTF.wrap32 isz))
          have hset5 : ExS Gen.prog ⟨l4, m, ro⟩
              (.set 5 (.call 11 [ctLoad])) .normal ⟨l5, m, ro⟩ :=
            ExS.set (v := .int IntTy.i32 (GlTF.wrap32 isz)) hiszLoad
          have hl5_0 : l5 0 = some (.ptr mp mq) := by simp [l5, Locals.upd, hl4_0]
          have hl5_1 : l5 1 = some (.ptr ap aq) := by simp [l5, Locals.upd, hl4_1]
          have hl5_2 : l5 2 = some (.int IntTy.u64 elem) := by simp [l5, Locals.upd, hl4_2]
          have hl5_3 : l5 3 = some (.int IntTy.u64 nVal) := by simp [l5, Locals.upd, hl4_3]
          have hl5_4 : l5 4 = some (.ptr bvbase.b (bvbase.o + iwI * 128)) := by simp [l5, Locals.upd, hl4_4]
          have hl5_5 : l5 5 = some (.int IntTy.i32 (GlTF.wrap32 isz)) := by simp [l5, Locals.upd]
          have hioff5 : EvE Gen.prog ⟨l5, m, ro⟩ ioffLoad
              (.int IntTy.u64 a.sparse.indices.byteOffset.toNat) :=
            evField3Load l5 m ro 1 ap aq ablk hl5_1 ha 88 8 0 IntTy.u64 8
              a.sparse.indices.byteOffset.toNat rfl (by omega) (u64_toNat_lt _) hsp_ioff
          have hibvLen5 : EvE Gen.prog ⟨l5, m, ro⟩
              (.load (.int IntTy.u64) (.field (.var 4) 32))
              (.int IntTy.u64 bvI.byteLength.toNat) :=
            evFieldU64 l5 m ro 4 bvbase.b (bvbase.o + iwI * 128) bvblk hl5_4 hbvblk 32
              bvI.byteLength.toNat (by have := hbvs.hbnd iwI hilt; omega)
              (u64_toNat_lt _) (by simpa [bvI] using hbvs.hlen iwI hilt)
          have hcall46 : EvE Gen.prog ⟨l5, m, ro⟩
              (.call 46 [(.var 3), (.var 5), ioffLoad,
                (.load (.int IntTy.u64) (.field (.var 4) 32))])
              (.int IntTy.i32 (if sparseIndicesSpec nVal isz
                a.sparse.indices.byteOffset.toNat bvI.byteLength.toNat then 1 else 0)) :=
            evCallSparseIndices l5 m ro nVal a.sparse.indices.byteOffset.toNat
              bvI.byteLength.toNat isz _ _ _ _
              (i32ToU64_lt _) (u64_toNat_lt _) (u64_toNat_lt _)
              (EvE.var (p := Gen.prog) (s := ⟨l5, m, ro⟩) (i := 3) hl5_3)
              (EvE.var (p := Gen.prog) (s := ⟨l5, m, ro⟩) (i := 5) hl5_5)
              hioff5 hibvLen5
          have hlnot46 : EvE Gen.prog ⟨l5, m, ro⟩
              (.un .lnot IntTy.i32 (.call 46 [(.var 3), (.var 5), ioffLoad,
                (.load (.int IntTy.u64) (.field (.var 4) 32))]))
              (boolVal (!(sparseIndicesSpec nVal isz
                a.sparse.indices.byteOffset.toNat bvI.byteLength.toNat))) :=
            evLnotBool l5 m ro _ _ (by simpa [boolVal] using hcall46)
          by_cases h46 : sparseIndicesSpec nVal isz
              a.sparse.indices.byteOffset.toNat bvI.byteLength.toNat = true
          · have h46F : (!(sparseIndicesSpec nVal isz
                a.sparse.indices.byteOffset.toNat bvI.byteLength.toNat)) = false := by
              simp [h46]
            have htr46 : truthy (boolVal (!(sparseIndicesSpec nVal isz
                a.sparse.indices.byteOffset.toNat bvI.byteLength.toNat))) = .ok false := by
              simp [truthy_boolVal, h46F]
            have hskip46 : ExS Gen.prog ⟨l5, m, ro⟩ c46Ite .normal ⟨l5, m, ro⟩ :=
              ExS.ite (a := retZero) (b := .skip) (bc := false) hlnot46 htr46 ExS.skip
            have hblockN : ExS Gen.prog ⟨l3, m, ro⟩ indBlock .normal ⟨l5, m, ro⟩ := by
              have h := ExS.seq hset4 (ExS.seq hset5 hskip46)
              simpa [indBlock, c46Ite] using h
            have hiteN : ExS Gen.prog ⟨l3, m, ro⟩ indIte .normal ⟨l5, m, ro⟩ :=
              ExS.ite (a := indBlock) (b := .skip) (bc := true) higoodE hgoodT hblockN
            have vp := valPart l5 hl5_0 hl5_1 hl5_2 hl5_3
            by_cases hv : valCond = true
            · obtain ⟨stv, hvalEx, hvalMem⟩ := vp.1 hv
              have hcore : ExS Gen.prog ⟨l3, m, ro⟩ (.seq indIte valIte) .normal stv :=
                ExS.seq hiteN hvalEx
              have hrestB : ExS Gen.prog ⟨l3, m, ro⟩
                  (.seq c22Ite (.seq indIte valIte)) .normal stv :=
                ExS.seq hskip22 hcore
              have hrestA : ExS Gen.prog ⟨loc, m, ro⟩ restA .normal stv := by
                have h := ExS.seq hset3 hrestB
                simpa [restA, set3Stmt] using h
              have hinner : ExS Gen.prog ⟨loc, m, ro⟩ innerStmt .normal stv := by
                have h := ExS.seq hskip45 hrestA
                simpa [innerStmt, c45Ite] using h
              have hspT : accessorSparseSpec mo a elem = true := by
                rw [hspecExpand]
                simp [h45, h22, hgetIbv, h46, hv, isz]
              rw [show (if accessorSparseSpec mo a elem then (1 : Nat) else 0) = 1 by simp [hspT]]
              obtain ⟨sfin, hfin, hmem⟩ := wrapNorm stv hvalMem hinner
              exact ⟨sfin, hfin, hmem⟩
            · have hvF : valCond = false := Bool.eq_false_iff.mpr hv
              obtain ⟨stv, hvalEx, hvalMem⟩ := vp.2 hvF
              have hcore : ExS Gen.prog ⟨l3, m, ro⟩ (.seq indIte valIte)
                  (.ret (some (.int IntTy.i32 0))) stv :=
                ExS.seq hiteN hvalEx
              have hrestB : ExS Gen.prog ⟨l3, m, ro⟩
                  (.seq c22Ite (.seq indIte valIte))
                  (.ret (some (.int IntTy.i32 0))) stv :=
                ExS.seq hskip22 hcore
              have hrestA : ExS Gen.prog ⟨loc, m, ro⟩ restA
                  (.ret (some (.int IntTy.i32 0))) stv := by
                have h := ExS.seq hset3 hrestB
                simpa [restA, set3Stmt] using h
              have hinner : ExS Gen.prog ⟨loc, m, ro⟩ innerStmt
                  (.ret (some (.int IntTy.i32 0))) stv := by
                have h := ExS.seq hskip45 hrestA
                simpa [innerStmt, c45Ite] using h
              have hspF : accessorSparseSpec mo a elem = false := by
                rw [hspecExpand]
                simp [h45, h22, hgetIbv, h46, hvF, isz]
              rw [show (if accessorSparseSpec mo a elem then (1 : Nat) else 0) = 0 by simp [hspF]]
              obtain ⟨sfin, hfin, hmem⟩ := wrapRet0 stv hvalMem hinner
              exact ⟨sfin, hfin, hmem⟩
          · have h46F : sparseIndicesSpec nVal isz
              a.sparse.indices.byteOffset.toNat bvI.byteLength.toNat = false :=
              Bool.eq_false_iff.mpr h46
            have htr46 : truthy (boolVal (!(sparseIndicesSpec nVal isz
                a.sparse.indices.byteOffset.toNat bvI.byteLength.toNat))) = .ok true := by
              simp [truthy_boolVal, h46F]
            have hret46 : ExS Gen.prog ⟨l5, m, ro⟩ c46Ite
                (.ret (some (.int IntTy.i32 0))) ⟨l5, m, ro⟩ :=
              ExS.ite (a := retZero) (b := .skip) (bc := true) hlnot46 htr46
                (ExS.ret (EvE.const (v := .int IntTy.i32 0)))
            have hblockR : ExS Gen.prog ⟨l3, m, ro⟩ indBlock
                (.ret (some (.int IntTy.i32 0))) ⟨l5, m, ro⟩ := by
              have h := ExS.seq hset4 (ExS.seq hset5 hret46)
              simpa [indBlock, c46Ite] using h
            have hiteR : ExS Gen.prog ⟨l3, m, ro⟩ indIte
                (.ret (some (.int IntTy.i32 0))) ⟨l5, m, ro⟩ :=
              ExS.ite (a := indBlock) (b := .skip) (bc := true) higoodE hgoodT hblockR
            have hcore : ExS Gen.prog ⟨l3, m, ro⟩ (.seq indIte valIte)
                (.ret (some (.int IntTy.i32 0))) ⟨l5, m, ro⟩ :=
              ExS.seq_ret (b := valIte) hiteR
            have hrestB : ExS Gen.prog ⟨l3, m, ro⟩
                (.seq c22Ite (.seq indIte valIte))
                (.ret (some (.int IntTy.i32 0))) ⟨l5, m, ro⟩ :=
              ExS.seq hskip22 hcore
            have hrestA : ExS Gen.prog ⟨loc, m, ro⟩ restA
                (.ret (some (.int IntTy.i32 0))) ⟨l5, m, ro⟩ := by
              have h := ExS.seq hset3 hrestB
              simpa [restA, set3Stmt] using h
            have hinner : ExS Gen.prog ⟨loc, m, ro⟩ innerStmt
                (.ret (some (.int IntTy.i32 0))) ⟨l5, m, ro⟩ := by
              have h := ExS.seq hskip45 hrestA
              simpa [innerStmt, c45Ite] using h
            have hspF : accessorSparseSpec mo a elem = false := by
              rw [hspecExpand]
              simp [h45, h22, hgetIbv, h46F, isz]
            rw [show (if accessorSparseSpec mo a elem then (1 : Nat) else 0) = 0 by simp [hspF]]
            exact wrapRet0 ⟨l5, m, ro⟩ rfl hinner
        · have higoodF : igood = false := Bool.eq_false_iff.mpr higood
          have hgoodTruth : truthy (boolVal igood) = .ok false := by
            simp [truthy_boolVal, higoodF]
          have hskipInd : ExS Gen.prog ⟨l3, m, ro⟩ indIte .normal ⟨l3, m, ro⟩ :=
            ExS.ite (a := indBlock) (b := .skip) (bc := false) higoodE hgoodTruth ExS.skip
          have hgetNoneI : GlTF.getIdx? mo.bufferViews a.sparse.indices.bufferView = none := by
            by_cases hneg : a.sparse.indices.bufferView.toInt < 0
            · exact getIdx?_eq_none_of_neg mo.bufferViews a.sparse.indices.bufferView hneg
            · have hnn : 0 ≤ a.sparse.indices.bufferView.toInt := by omega
              have hgeLen : iwI ≥ mo.bufferViews.length := by
                have hnot : ¬ iwI < mo.bufferViews.length := by
                  intro hlt
                  have h1 : decide (0 ≤ ixI.toInt) = true := decide_eq_true_eq.mpr hnn
                  have h2 : decide (iwI < mo.bufferViews.length) = true := decide_eq_true_eq.mpr hlt
                  have : igood = true := by simp [igood, h1, h2]
                  rw [higoodF] at this; contradiction
                omega
              have hiw : iwI = ixI.toInt.toNat := by
                have := wrap32_eq_of_nonneg ixI hnn; omega
              dsimp [ixI, iwI] at hnn hgeLen hiw
              exact getIdx?_eq_none_of_ge mo.bufferViews a.sparse.indices.bufferView hnn (by omega)
          have vp := valPart l3 hl3_0 hl3_1 hl3_2 hl3_3
          by_cases hv : valCond = true
          · obtain ⟨stv, hvalEx, hvalMem⟩ := vp.1 hv
            have hcore : ExS Gen.prog ⟨l3, m, ro⟩ (.seq indIte valIte) .normal stv :=
              ExS.seq hskipInd hvalEx
            have hrestB : ExS Gen.prog ⟨l3, m, ro⟩
                (.seq c22Ite (.seq indIte valIte)) .normal stv :=
              ExS.seq hskip22 hcore
            have hrestA : ExS Gen.prog ⟨loc, m, ro⟩ restA .normal stv := by
              have h := ExS.seq hset3 hrestB
              simpa [restA, set3Stmt] using h
            have hinner : ExS Gen.prog ⟨loc, m, ro⟩ innerStmt .normal stv := by
              have h := ExS.seq hskip45 hrestA
              simpa [innerStmt, c45Ite] using h
            have hspT : accessorSparseSpec mo a elem = true := by
              rw [hspecExpand]
              simp [h45, h22, hgetNoneI, hv]
            rw [show (if accessorSparseSpec mo a elem then (1 : Nat) else 0) = 1 by simp [hspT]]
            obtain ⟨sfin, hfin, hmem⟩ := wrapNorm stv hvalMem hinner
            exact ⟨sfin, hfin, hmem⟩
          · have hvF : valCond = false := Bool.eq_false_iff.mpr hv
            obtain ⟨stv, hvalEx, hvalMem⟩ := vp.2 hvF
            have hcore : ExS Gen.prog ⟨l3, m, ro⟩ (.seq indIte valIte)
                (.ret (some (.int IntTy.i32 0))) stv :=
              ExS.seq hskipInd hvalEx
            have hrestB : ExS Gen.prog ⟨l3, m, ro⟩
                (.seq c22Ite (.seq indIte valIte))
                (.ret (some (.int IntTy.i32 0))) stv :=
              ExS.seq hskip22 hcore
            have hrestA : ExS Gen.prog ⟨loc, m, ro⟩ restA
                (.ret (some (.int IntTy.i32 0))) stv := by
              have h := ExS.seq hset3 hrestB
              simpa [restA, set3Stmt] using h
            have hinner : ExS Gen.prog ⟨loc, m, ro⟩ innerStmt
                (.ret (some (.int IntTy.i32 0))) stv := by
              have h := ExS.seq hskip45 hrestA
              simpa [innerStmt, c45Ite] using h
            have hspF : accessorSparseSpec mo a elem = false := by
              rw [hspecExpand]
              simp [h45, h22, hgetNoneI, hvF]
            rw [show (if accessorSparseSpec mo a elem then (1 : Nat) else 0) = 0 by simp [hspF]]
            exact wrapRet0 stv hvalMem hinner
      · have h22F : Validate.validSparseIndexCT a.sparse.indices.componentType = false :=
          Bool.eq_false_iff.mpr h22
        have htr22 : truthy (boolVal (!(Validate.validSparseIndexCT a.sparse.indices.componentType))) = .ok true := by
          simp [truthy_boolVal, h22F]
        have hite22 : ExS Gen.prog ⟨l3, m, ro⟩ c22Ite
            (.ret (some (.int IntTy.i32 0))) ⟨l3, m, ro⟩ :=
          ExS.ite (a := retZero) (b := .skip) (bc := true) hlnot22 htr22
            (ExS.ret (EvE.const (v := .int IntTy.i32 0)))
        have hrestB : ExS Gen.prog ⟨l3, m, ro⟩
            (.seq c22Ite (.seq indIte valIte))
            (.ret (some (.int IntTy.i32 0))) ⟨l3, m, ro⟩ :=
          ExS.seq_ret (b := (.seq indIte valIte)) hite22
        have hrestA : ExS Gen.prog ⟨loc, m, ro⟩ restA
            (.ret (some (.int IntTy.i32 0))) ⟨l3, m, ro⟩ := by
          have h := ExS.seq hset3 hrestB
          simpa [restA, set3Stmt] using h
        have hinner : ExS Gen.prog ⟨loc, m, ro⟩ innerStmt
            (.ret (some (.int IntTy.i32 0))) ⟨l3, m, ro⟩ := by
          have h := ExS.seq hskip45 hrestA
          simpa [innerStmt, c45Ite] using h
        have hspF : accessorSparseSpec mo a elem = false := by
          rw [hspecExpand]
          simp [h45, h22F]
        rw [show (if accessorSparseSpec mo a elem then (1 : Nat) else 0) = 0 by simp [hspF]]
        exact wrapRet0 ⟨l3, m, ro⟩ rfl hinner
    · have h45F : sparseCountSpec a.sparse.count a.count.toNat = false :=
        Bool.eq_false_iff.mpr h45
      have htr45 : truthy (boolVal (!(sparseCountSpec a.sparse.count a.count.toNat))) = .ok true := by
        simp [truthy_boolVal, h45F]
      have hite45 : ExS Gen.prog ⟨loc, m, ro⟩ c45Ite
          (.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ :=
        ExS.ite (a := retZero) (b := .skip) (bc := true) hlnot45 htr45
          (ExS.ret (EvE.const (v := .int IntTy.i32 0)))
      have hinner : ExS Gen.prog ⟨loc, m, ro⟩ innerStmt
          (.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ := by
        have h := ExS.seq_ret (b := restA) hite45
        simpa [innerStmt] using h
      have hspF : accessorSparseSpec mo a elem = false := by
        rw [hspecExpand]
        simp [h45F]
      rw [show (if accessorSparseSpec mo a elem then (1 : Nat) else 0) = 0 by simp [hspF]]
      exact wrapRet0 ⟨loc, m, ro⟩ rfl hinner


theorem validAccessorCT_compSize_pos (ct : Int32)
    (h : Validate.validAccessorCT ct = true) : 0 < (GlTF.componentSize ct).toInt := by
  unfold GlTF.componentSize
  by_cases h1 : ct = CT.byte ∨ ct = CT.ubyte
  · rw [if_pos h1]; decide
  · rw [if_neg h1]
    by_cases h2 : ct = CT.short ∨ ct = CT.ushort
    · rw [if_pos h2]; decide
    · rw [if_neg h2]
      by_cases h3 : ct = CT.int ∨ ct = CT.uint ∨ ct = CT.float
      · rw [if_pos h3]; decide
      · rw [if_neg h3]
        by_cases h4 : ct = CT.double
        · rw [if_pos h4]; decide
        · rw [if_neg h4]
          exfalso
          unfold Validate.validAccessorCT at h
          simp only [Bool.or_eq_true, beq_iff_eq] at h
          simp [CT.byte, CT.ubyte, CT.short, CT.ushort, CT.uint, CT.float] at h
          simp [CT.byte, CT.ubyte, CT.short, CT.ushort, CT.uint, CT.float] at h1 h2 h3 h4
          simp [h1, h2, h3, h4] at h

theorem numComponents_pos_le16 (ty : Int32)
    (h : 0 < (GlTF.numComponents ty).toInt) :
    (GlTF.numComponents ty).toInt.toNat ≤ 16 := by
  rcases numComp_cases ty with h1 | h1 | h1 | h1 | h1 | h1 | h1
  · rw [h1]; decide
  · rw [h1]; decide
  · rw [h1]; decide
  · rw [h1]; decide
  · rw [h1]; decide
  · rw [h1]; decide
  · rw [h1] at h; exact absurd h (by decide)

theorem i32ToU64_lt_of_pos (x : Int32) (h : 0 ≤ x.toInt) :
    i32ToU64 x < 4294967296 := by
  rw [i32ToU64_eq_toNat x h]
  have := int32_toInt_lt x
  omega

theorem compSize_le8 (ct : Int32) (h : Validate.validAccessorCT ct = true) :
    (GlTF.componentSize ct).toInt.toNat ≤ 8 := by
  have hpos := validAccessorCT_compSize_pos ct h
  rcases compSize_cases ct with h1 | h1 | h1 | h1 | h1
  · rw [h1]; decide
  · rw [h1]; decide
  · rw [h1]; decide
  · rw [h1]; decide
  · rw [h1] at hpos; exact absurd hpos (by decide)

theorem elemSize_mul_lt (ct ty : Int32)
    (hct : Validate.validAccessorCT ct = true) :
    (GlTF.componentSize ct).toInt.toNat * (GlTF.numComponents ty).toInt.toNat < 18446744073709551616 := by
  have hc := compSize_le8 ct hct
  have hn : (GlTF.numComponents ty).toInt.toNat < 4294967296 := by
    have hlt := int32_toInt_lt (GlTF.numComponents ty)
    have hge := int32_toInt_ge (GlTF.numComponents ty)
    by_cases hnn : 0 ≤ (GlTF.numComponents ty).toInt
    · have := Int.toNat_of_nonneg hnn; omega
    · have : (GlTF.numComponents ty).toInt.toNat = 0 := Int.toNat_of_nonpos (by omega)
      omega
  have hprod := Nat.mul_le_mul hc (Nat.le_of_lt hn)
  have hle : 8 * 4294967296 = 34359738368 := by decide
  omega

theorem evCallAccessorBvOk (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block) (bvbase : Loc) (bvblk : Block)
    (ap aq : Nat) (ablk : Block) (mo : Model) (a : Accessor)
    (cs nc : Int32) (e0 e1 e2 e3 : Expr)
    (h0 : loc 0 = some (.ptr mp mq)) (hm : m mp = some mblk)
    (hmblk : mq + 68 ≤ mblk.length)
    (hbvptr : 0 < mo.bufferViews.length → List.take 8 (List.drop (mq + 56) mblk) =
      encodeLE 8 (ptrPack (.ptr bvbase.b bvbase.o)))
    (hbvbase : bvbase.Ok)
    (hbvcount : List.take 4 (List.drop (mq + 64) mblk) =
      encodeLE 4 mo.bufferViews.length)
    (hbvlen : mo.bufferViews.length < 4294967296)
    (hbvs : BVArrayAt m bvbase bvblk mo.bufferViews)
    (h1 : loc 1 = some (.ptr ap aq)) (ha : m ap = some ablk)
    (haend : aq + 48 ≤ ablk.length)
    (hafield : List.take 4 (List.drop (aq + 16) ablk) =
      encodeLE 4 (GlTF.wrap32 a.bufferView))
    (habo : List.take 8 (List.drop (aq + 24) ablk) =
      encodeLE 8 a.byteOffset.toNat)
    (hacount : List.take 8 (List.drop (aq + 40) ablk) =
      encodeLE 8 a.count.toNat)
    (helemSize : i32ToU64 cs * i32ToU64 nc = Validate.elemSize a)
    (hmulLt : i32ToU64 cs * i32ToU64 nc < 18446744073709551616)
    (he0 : EvE Gen.prog ⟨loc, m, ro⟩ e0 (.ptr mp mq))
    (he1 : EvE Gen.prog ⟨loc, m, ro⟩ e1 (.ptr ap aq))
    (he2 : EvE Gen.prog ⟨loc, m, ro⟩ e2 (.int IntTy.i32 (GlTF.wrap32 cs)))
    (he3 : EvE Gen.prog ⟨loc, m, ro⟩ e3 (.int IntTy.i32 (GlTF.wrap32 nc))) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.call 42 [e0, e1, e2, e3])
      (.int IntTy.i32 (if Validate.accessorBVOk mo a then 1 else 0)) := by
  let vs : List Val := [.ptr mp mq, .ptr ap aq,
    .int IntTy.i32 (GlTF.wrap32 cs), .int IntTy.i32 (GlTF.wrap32 nc)]
  have hfl0 : frameLocals Gen.tg3__accessor_bv_ok.params vs 0 = some (.ptr mp mq) := rfl
  have hfl1 : frameLocals Gen.tg3__accessor_bv_ok.params vs 1 = some (.ptr ap aq) := rfl
  have hfl2 : frameLocals Gen.tg3__accessor_bv_ok.params vs 2 =
      some (.int IntTy.i32 (GlTF.wrap32 cs)) := rfl
  have hfl3 : frameLocals Gen.tg3__accessor_bv_ok.params vs 3 =
      some (.int IntTy.i32 (GlTF.wrap32 nc)) := rfl
  obtain ⟨s', hex, _⟩ := accessor_bv_ok_correct
    (loc := frameLocals Gen.tg3__accessor_bv_ok.params vs)
    (m := m) (ro := true) mp mq mblk bvbase bvblk ap aq ablk mo a cs nc
    hfl0 hm hmblk hbvptr hbvbase hbvcount hbvlen hbvs hfl1 ha haend
    hafield habo hacount hfl2 hfl3 helemSize hmulLt
  exact EvE.call (f := 42) (args := [e0, e1, e2, e3]) (vs := vs)
    (fn := Gen.tg3__accessor_bv_ok) (s' := s')
    (EvArgs.cons he0 (EvArgs.cons he1 (EvArgs.cons he2 (EvArgs.cons he3 EvArgs.nil))))
    rfl rfl hex

theorem evCallAccessorSparseOk (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block) (bvbase : Loc) (bvblk : Block)
    (ap aq : Nat) (ablk : Block) (mo : Model) (a : Accessor) (elem : Nat)
    (e0 e1 e2 : Expr)
    (h0 : loc 0 = some (.ptr mp mq)) (hm : m mp = some mblk)
    (hmblk : mq + 68 ≤ mblk.length)
    (hbvptr : 0 < mo.bufferViews.length → List.take 8 (List.drop (mq + 56) mblk) =
      encodeLE 8 (ptrPack (.ptr bvbase.b bvbase.o)))
    (hbvbase : bvbase.Ok)
    (hbvcount : List.take 4 (List.drop (mq + 64) mblk) =
      encodeLE 4 mo.bufferViews.length)
    (hbvlen : mo.bufferViews.length < 4294967296)
    (hbvs : BVArrayAt m bvbase bvblk mo.bufferViews)
    (h1 : loc 1 = some (.ptr ap aq)) (ha : m ap = some ablk)
    (haend : aq + 200 ≤ ablk.length)
    (hsp_is : List.take 4 (List.drop (aq + 92) ablk) =
      encodeLE 4 (GlTF.wrap32 a.sparse.isSparse))
    (hsp_count : List.take 4 (List.drop (aq + 88) ablk) =
      encodeLE 4 (GlTF.wrap32 a.sparse.count))
    (hsp_ict : List.take 4 (List.drop (aq + 108) ablk) =
      encodeLE 4 (GlTF.wrap32 a.sparse.indices.componentType))
    (hsp_ibv : List.take 4 (List.drop (aq + 104) ablk) =
      encodeLE 4 (GlTF.wrap32 a.sparse.indices.bufferView))
    (hsp_ioff : List.take 8 (List.drop (aq + 96) ablk) =
      encodeLE 8 a.sparse.indices.byteOffset.toNat)
    (hsp_vbv : List.take 4 (List.drop (aq + 184) ablk) =
      encodeLE 4 (GlTF.wrap32 a.sparse.values.bufferView))
    (hsp_voff : List.take 8 (List.drop (aq + 192) ablk) =
      encodeLE 8 a.sparse.values.byteOffset.toNat)
    (hcount : List.take 8 (List.drop (aq + 40) ablk) =
      encodeLE 8 a.count.toNat)
    (helemEq : elem = Validate.elemSize a)
    (helemLt : elem < 18446744073709551616)
    (he0 : EvE Gen.prog ⟨loc, m, ro⟩ e0 (.ptr mp mq))
    (he1 : EvE Gen.prog ⟨loc, m, ro⟩ e1 (.ptr ap aq))
    (he2 : EvE Gen.prog ⟨loc, m, ro⟩ e2 (.int IntTy.u64 elem)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.call 44 [e0, e1, e2])
      (.int IntTy.i32 (if Validate.sparseOk mo a then 1 else 0)) := by
  let vs : List Val := [.ptr mp mq, .ptr ap aq, .int IntTy.u64 elem]
  have hfl0 : frameLocals Gen.tg3__accessor_sparse_ok.params vs 0 = some (.ptr mp mq) := rfl
  have hfl1 : frameLocals Gen.tg3__accessor_sparse_ok.params vs 1 = some (.ptr ap aq) := rfl
  have hfl2 : frameLocals Gen.tg3__accessor_sparse_ok.params vs 2 =
      some (.int IntTy.u64 elem) := rfl
  obtain ⟨s', hex, _⟩ := accessor_sparse_ok_correct
    (loc := frameLocals Gen.tg3__accessor_sparse_ok.params vs)
    (m := m) (ro := true) mp mq mblk bvbase bvblk ap aq ablk mo a elem
    hfl0 hm hmblk hbvptr hbvbase hbvcount hbvlen hbvs hfl1 ha haend
    hsp_is hsp_count hsp_ict hsp_ibv hsp_ioff hsp_vbv hsp_voff hcount
    hfl2 helemLt
  have hEq : accessorSparseSpec mo a elem = Validate.sparseOk mo a :=
    accessorSparseSpec_eq mo a elem helemEq
  exact EvE.call (f := 44) (args := [e0, e1, e2]) (vs := vs)
    (fn := Gen.tg3__accessor_sparse_ok) (s' := s')
    (EvArgs.cons he0 (EvArgs.cons he1 (EvArgs.cons he2 EvArgs.nil)))
    rfl rfl (by
      show ExS Gen.prog ⟨frameLocals Gen.tg3__accessor_sparse_ok.params vs, m, true⟩
        Gen.tg3__accessor_sparse_ok.body
        (.ret (some (.int IntTy.i32 (if Validate.sparseOk mo a then 1 else 0)))) s'
      rw [← hEq]
      exact hex)


theorem accessor_ok_correct (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block) (bvbase : Loc) (bvblk : Block)
    (ap aq : Nat) (ablk : Block) (mo : Model) (a : Accessor)
    (h0 : loc 0 = some (.ptr mp mq)) (hm : m mp = some mblk)
    (hmblk : mq + 68 ≤ mblk.length)
    (hbvptr : 0 < mo.bufferViews.length → List.take 8 (List.drop (mq + 56) mblk) =
      encodeLE 8 (ptrPack (.ptr bvbase.b bvbase.o)))
    (hbvbase : bvbase.Ok)
    (hbvcount : List.take 4 (List.drop (mq + 64) mblk) =
      encodeLE 4 mo.bufferViews.length)
    (hbvlen : mo.bufferViews.length < 4294967296)
    (hbvs : BVArrayAt m bvbase bvblk mo.bufferViews)
    (h1 : loc 1 = some (.ptr ap aq)) (ha : m ap = some ablk)
    (haend : aq + 200 ≤ ablk.length)
    (hctField : List.take 4 (List.drop (aq + 36) ablk) =
      encodeLE 4 (GlTF.wrap32 a.componentType))
    (htyField : List.take 4 (List.drop (aq + 48) ablk) =
      encodeLE 4 (GlTF.wrap32 a.type))
    (hafield : List.take 4 (List.drop (aq + 16) ablk) =
      encodeLE 4 (GlTF.wrap32 a.bufferView))
    (habo : List.take 8 (List.drop (aq + 24) ablk) =
      encodeLE 8 a.byteOffset.toNat)
    (hacount : List.take 8 (List.drop (aq + 40) ablk) =
      encodeLE 8 a.count.toNat)
    (hsp_is : List.take 4 (List.drop (aq + 92) ablk) =
      encodeLE 4 (GlTF.wrap32 a.sparse.isSparse))
    (hsp_count : List.take 4 (List.drop (aq + 88) ablk) =
      encodeLE 4 (GlTF.wrap32 a.sparse.count))
    (hsp_ict : List.take 4 (List.drop (aq + 108) ablk) =
      encodeLE 4 (GlTF.wrap32 a.sparse.indices.componentType))
    (hsp_ibv : List.take 4 (List.drop (aq + 104) ablk) =
      encodeLE 4 (GlTF.wrap32 a.sparse.indices.bufferView))
    (hsp_ioff : List.take 8 (List.drop (aq + 96) ablk) =
      encodeLE 8 a.sparse.indices.byteOffset.toNat)
    (hsp_vbv : List.take 4 (List.drop (aq + 184) ablk) =
      encodeLE 4 (GlTF.wrap32 a.sparse.values.bufferView))
    (hsp_voff : List.take 8 (List.drop (aq + 192) ablk) =
      encodeLE 8 a.sparse.values.byteOffset.toNat) :
    ∃ s', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__accessor_ok.body
      (.ret (some (.int IntTy.i32
        (if Validate.accessorOk mo a then 1 else 0)))) s' ∧
      s'.mem = m := by
  let retZero : Stmt := .ret (some (.const (.int IntTy.i32 0)))
  let retOne : Stmt := .ret (some (.const (.int IntTy.i32 1)))
  let ctLoad : Expr := .load (.int IntTy.i32) (.field (.var 1) 36)
  let tyLoad : Expr := .load (.int IntTy.i32) (.field (.var 1) 48)
  let ite44 : Stmt :=
    (.ite (.un .lnot IntTy.i32 (.call 44 [(.var 0), (.var 1), (.var 4)]))
      retZero .skip)
  let tail44 : Stmt := (.seq ite44 retOne)
  let ite42 : Stmt :=
    (.ite (.un .lnot IntTy.i32 (.call 42 [(.var 0), (.var 1), (.var 2), (.var 3)]))
      retZero .skip)
  let tail42 : Stmt := (.seq ite42 tail44)
  let set4Stmt : Stmt :=
    (.set 4 (.bin .mul (some IntTy.u64)
      (.cast IntTy.u64 (.var 2)) (.cast IntTy.u64 (.var 3))))
  let tail4 : Stmt := (.seq set4Stmt tail42)
  let sizeIte : Stmt :=
    (.ite (.lor
      (.bin .le (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
      (.bin .le (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0))))
      retZero .skip)
  let tailSize : Stmt := (.seq sizeIte tail4)
  let call11 : Stmt := (.call (some 2) 11 [ctLoad])
  let call12 : Stmt := (.call (some 3) 12 [tyLoad])
  let afterCt : Stmt := (.seq call11 (.seq call12 tailSize))
  let ctIte : Stmt :=
    (.ite (.un .lnot IntTy.i32 (.call 21 [ctLoad])) retZero .skip)
  let bodyStmt : Stmt := (.seq ctIte afterCt)
  have hbody : Gen.tg3__accessor_ok.body = bodyStmt := by
    dsimp [bodyStmt, ctIte, afterCt, call11, call12, tailSize, sizeIte,
      tail4, set4Stmt, tail42, ite42, tail44, ite44, retZero, retOne,
      ctLoad, tyLoad]
    rfl
  rw [hbody]
  let ct := a.componentType
  let ty := a.type
  let cs := GlTF.componentSize ct
  let nc := GlTF.numComponents ty
  have hctLoad : EvE Gen.prog ⟨loc, m, ro⟩ ctLoad
      (.int IntTy.i32 (GlTF.wrap32 ct)) :=
    evFieldI32 loc m ro 1 ap aq ablk h1 ha 36 (GlTF.wrap32 ct)
      (by omega) (t3_w32 ct) (by simpa [ct] using hctField)
  have hcall21 : EvE Gen.prog ⟨loc, m, ro⟩ (.call 21 [ctLoad])
      (.int IntTy.i32 (if Validate.validAccessorCT ct then 1 else 0)) :=
    evCallCtAccessor loc m ro ctLoad ct hctLoad
  have hlnot21 : EvE Gen.prog ⟨loc, m, ro⟩
      (.un .lnot IntTy.i32 (.call 21 [ctLoad]))
      (boolVal (!(Validate.validAccessorCT ct))) :=
    evLnotBool loc m ro _ _ (by simpa [boolVal] using hcall21)
  by_cases hct : Validate.validAccessorCT ct = true
  · have hctF : (!(Validate.validAccessorCT ct)) = false := by simp [hct]
    have htr21 : truthy (boolVal (!(Validate.validAccessorCT ct))) = .ok false := by
      simp [truthy_boolVal, hctF]
    have hskipCt : ExS Gen.prog ⟨loc, m, ro⟩ ctIte .normal ⟨loc, m, ro⟩ :=
      ExS.ite (a := retZero) (b := .skip) (bc := false) hlnot21 htr21 ExS.skip
    have hcall11Ex : ExS Gen.prog ⟨loc, m, ro⟩ call11 .normal
        ⟨loc.upd 2 (.int IntTy.i32 (GlTF.wrap32 cs)), m, ro⟩ :=
      exsCallComponentSizeDst loc m ro 2 0 ctLoad ct hctLoad
    let l2 : Locals := loc.upd 2 (.int IntTy.i32 (GlTF.wrap32 cs))
    have hl2_0 : l2 0 = some (.ptr mp mq) := by simp [l2, Locals.upd, h0]
    have hl2_1 : l2 1 = some (.ptr ap aq) := by simp [l2, Locals.upd, h1]
    have hl2_2 : l2 2 = some (.int IntTy.i32 (GlTF.wrap32 cs)) := by simp [l2, Locals.upd]
    have htyLoad : EvE Gen.prog ⟨l2, m, ro⟩ tyLoad
        (.int IntTy.i32 (GlTF.wrap32 ty)) :=
      evFieldI32 l2 m ro 1 ap aq ablk hl2_1 ha 48 (GlTF.wrap32 ty)
        (by omega) (t3_w32 ty) (by simpa [ty] using htyField)
    have hcall12Ex : ExS Gen.prog ⟨l2, m, ro⟩ call12 .normal
        ⟨l2.upd 3 (.int IntTy.i32 (GlTF.wrap32 nc)), m, ro⟩ :=
      exsCallNumComponentsDst l2 m ro 3 0 tyLoad ty htyLoad
    let l3 : Locals := l2.upd 3 (.int IntTy.i32 (GlTF.wrap32 nc))
    have hl3_0 : l3 0 = some (.ptr mp mq) := by simp [l3, Locals.upd, hl2_0]
    have hl3_1 : l3 1 = some (.ptr ap aq) := by simp [l3, Locals.upd, hl2_1]
    have hl3_2 : l3 2 = some (.int IntTy.i32 (GlTF.wrap32 cs)) := by simp [l3, Locals.upd, hl2_2]
    have hl3_3 : l3 3 = some (.int IntTy.i32 (GlTF.wrap32 nc)) := by simp [l3, Locals.upd]
    let badSize : Bool :=
      decide (IntTy.toInt IntTy.i32 (GlTF.wrap32 cs) ≤ 0) ||
      decide (IntTy.toInt IntTy.i32 (GlTF.wrap32 nc) ≤ 0)
    have hle2 : EvE Gen.prog ⟨l3, m, ro⟩
        (.bin .le (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
        (boolVal (decide (IntTy.toInt IntTy.i32 (GlTF.wrap32 cs) ≤ 0))) :=
      EvE.bin (EvE.var (p := Gen.prog) (s := ⟨l3, m, ro⟩) (i := 2) hl3_2)
        (EvE.const _) (evalBin_le_i32_toInt (GlTF.wrap32 cs) 0 (t3_w32 cs) (by decide))
    have hle3 : EvE Gen.prog ⟨l3, m, ro⟩
        (.bin .le (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
        (boolVal (decide (IntTy.toInt IntTy.i32 (GlTF.wrap32 nc) ≤ 0))) :=
      EvE.bin (EvE.var (p := Gen.prog) (s := ⟨l3, m, ro⟩) (i := 3) hl3_3)
        (EvE.const _) (evalBin_le_i32_toInt (GlTF.wrap32 nc) 0 (t3_w32 nc) (by decide))
    have hbadE : EvE Gen.prog ⟨l3, m, ro⟩
        (.lor
          (.bin .le (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
          (.bin .le (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0))))
        (boolVal badSize) := EvE.lor_bool hle2 hle3
    by_cases hbad : badSize = true
    · have hbadT : truthy (boolVal badSize) = .ok true := by
        rw [truthy_boolVal]; exact congrArg Res.ok hbad
      have hbadCases : IntTy.toInt IntTy.i32 (GlTF.wrap32 cs) ≤ 0 ∨
          IntTy.toInt IntTy.i32 (GlTF.wrap32 nc) ≤ 0 := by
        unfold badSize at hbad
        simpa [Bool.or_eq_true, decide_eq_true_eq] using hbad
      have hcsPos := validAccessorCT_compSize_pos ct hct
      have hcsNot : ¬ IntTy.toInt IntTy.i32 (GlTF.wrap32 cs) ≤ 0 := by
        rw [toInt_i32_wrap32']
        have hpos : 0 < cs.toInt := by simpa [cs] using hcsPos
        omega
      have hncLe : IntTy.toInt IntTy.i32 (GlTF.wrap32 nc) ≤ 0 := by
        rcases hbadCases with h | h
        · exact absurd h hcsNot
        · exact h
      have hncLe' : nc.toInt ≤ 0 := by simpa [toInt_i32_wrap32'] using hncLe
      have hncNotPos : ¬ (0 : Int32) < nc := by
        intro hpos
        have h0t : (0 : Int32).toInt = 0 := rfl
        have hlt := (int32_lt_iff_toInt 0 nc).mp hpos
        rw [h0t] at hlt; omega
      have hncDec : decide ((0 : Int32) < nc) = false :=
        decide_eq_false_iff_not.mpr hncNotPos
      have hiteSize : ExS Gen.prog ⟨l3, m, ro⟩ sizeIte
          (.ret (some (.int IntTy.i32 0))) ⟨l3, m, ro⟩ :=
        ExS.ite (a := retZero) (b := .skip) (bc := true) hbadE hbadT
          (ExS.ret (EvE.const (v := .int IntTy.i32 0)))
      have htail4 : ExS Gen.prog ⟨l3, m, ro⟩ tailSize
          (.ret (some (.int IntTy.i32 0))) ⟨l3, m, ro⟩ := by
        have h := ExS.seq_ret (b := tail4) hiteSize
        simpa [tailSize, sizeIte] using h
      have hwhole : ExS Gen.prog ⟨loc, m, ro⟩ bodyStmt
          (.ret (some (.int IntTy.i32 0))) ⟨l3, m, ro⟩ := by
        have h12 := ExS.seq hcall12Ex htail4
        have h11 := ExS.seq hcall11Ex h12
        have h := ExS.seq hskipCt h11
        simpa [bodyStmt, afterCt, call11, call12, tailSize, sizeIte, tail4] using h
      have hspecF : Validate.accessorOk mo a = false := by
        unfold Validate.accessorOk
        simp [ct, ty, nc, hct, hncDec]
      rw [show (if Validate.accessorOk mo a then (1 : Nat) else 0) = 0 by simp [hspecF]]
      exact ⟨⟨l3, m, ro⟩, hwhole, rfl⟩
    · have hbadF : badSize = false := Bool.eq_false_iff.mpr hbad
      have hbadTruth : truthy (boolVal badSize) = .ok false := by
        simp [truthy_boolVal, hbadF]
      have hskipSize : ExS Gen.prog ⟨l3, m, ro⟩ sizeIte .normal ⟨l3, m, ro⟩ :=
        ExS.ite (a := retZero) (b := .skip) (bc := false) hbadE hbadTruth ExS.skip
      have hcsPos := validAccessorCT_compSize_pos ct hct
      have hcsPos' : 0 ≤ cs.toInt := by
        have h : 0 < cs.toInt := by simpa [cs] using hcsPos
        omega
      have hncPos : 0 < IntTy.toInt IntTy.i32 (GlTF.wrap32 nc) := by
        by_cases hle : IntTy.toInt IntTy.i32 (GlTF.wrap32 nc) ≤ 0
        · have hle' : decide (IntTy.toInt IntTy.i32 (GlTF.wrap32 nc) ≤ 0) = true :=
            decide_eq_true_eq.mpr hle
          have : badSize = true := by simp [badSize, hle']
          exact absurd this hbad
        · omega
      have hncPos' : 0 < nc.toInt := by simpa [toInt_i32_wrap32'] using hncPos
      have hncPosN : 0 < (GlTF.numComponents ty).toInt := by simpa [nc] using hncPos'
      have hcsPosN : 0 ≤ (GlTF.componentSize ct).toInt := by simpa [cs] using hcsPos'
      have hcsEq : i32ToU64 cs = cs.toInt.toNat := by
        apply i32ToU64_eq_toNat; simpa [cs] using hcsPosN
      have hncEq : i32ToU64 nc = nc.toInt.toNat := by
        apply i32ToU64_eq_toNat; simpa [nc] using (by omega : 0 ≤ nc.toInt)
      have hmulLt : i32ToU64 cs * i32ToU64 nc < 18446744073709551616 := by
        rw [hcsEq, hncEq]
        change (GlTF.componentSize ct).toInt.toNat *
          (GlTF.numComponents ty).toInt.toNat < 18446744073709551616
        have h1 := compSize_le8 ct hct
        have h2 := numComponents_pos_le16 ty (by simpa using hncPosN)
        have hprod := Nat.mul_le_mul h1 h2
        have hle : 8 * 16 = 128 := by decide
        rw [hle] at hprod
        omega
      have helemSize : i32ToU64 cs * i32ToU64 nc = Validate.elemSize a := by
        rw [hcsEq, hncEq]
        unfold Validate.elemSize
        rfl
      have hcastCs : EvE Gen.prog ⟨l3, m, ro⟩ (.cast IntTy.u64 (.var 2))
          (.int IntTy.u64 (i32ToU64 cs)) := by
        refine EvE.cast (EvE.var (p := Gen.prog) (s := ⟨l3, m, ro⟩) (i := 2) hl3_2) ?_
        rw [evalCast_i32_u64_val, toInt_i32_wrap32']
        simp [i32ToU64]
      have hcastNc : EvE Gen.prog ⟨l3, m, ro⟩ (.cast IntTy.u64 (.var 3))
          (.int IntTy.u64 (i32ToU64 nc)) := by
        refine EvE.cast (EvE.var (p := Gen.prog) (s := ⟨l3, m, ro⟩) (i := 3) hl3_3) ?_
        rw [evalCast_i32_u64_val, toInt_i32_wrap32']
        simp [i32ToU64]
      let elem : Nat := i32ToU64 cs * i32ToU64 nc
      have hmulE : EvE Gen.prog ⟨l3, m, ro⟩
          (.bin .mul (some IntTy.u64)
            (.cast IntTy.u64 (.var 2)) (.cast IntTy.u64 (.var 3)))
          (.int IntTy.u64 elem) :=
        evMulU64 l3 m ro (i32ToU64 cs) (i32ToU64 nc) _ _ hcastCs hcastNc hmulLt
      let l4 : Locals := l3.upd 4 (.int IntTy.u64 elem)
      have hset4 : ExS Gen.prog ⟨l3, m, ro⟩ set4Stmt .normal ⟨l4, m, ro⟩ :=
        ExS.set (i := 4) (v := .int IntTy.u64 elem) hmulE
      have hl4_0 : l4 0 = some (.ptr mp mq) := by simp [l4, Locals.upd, hl3_0]
      have hl4_1 : l4 1 = some (.ptr ap aq) := by simp [l4, Locals.upd, hl3_1]
      have hl4_2 : l4 2 = some (.int IntTy.i32 (GlTF.wrap32 cs)) := by simp [l4, Locals.upd, hl3_2]
      have hl4_3 : l4 3 = some (.int IntTy.i32 (GlTF.wrap32 nc)) := by simp [l4, Locals.upd, hl3_3]
      have hl4_4 : l4 4 = some (.int IntTy.u64 elem) := by simp [l4, Locals.upd]
      have hcall42 : EvE Gen.prog ⟨l4, m, ro⟩
          (.call 42 [(.var 0), (.var 1), (.var 2), (.var 3)])
          (.int IntTy.i32 (if Validate.accessorBVOk mo a then 1 else 0)) :=
        evCallAccessorBvOk l4 m ro mp mq mblk bvbase bvblk ap aq ablk mo a cs nc
          (.var 0) (.var 1) (.var 2) (.var 3) hl4_0 hm hmblk hbvptr hbvbase hbvcount
          hbvlen hbvs hl4_1 ha (by omega) hafield habo hacount helemSize hmulLt
          (EvE.var (p := Gen.prog) (s := ⟨l4, m, ro⟩) (i := 0) hl4_0)
          (EvE.var (p := Gen.prog) (s := ⟨l4, m, ro⟩) (i := 1) hl4_1)
          (EvE.var (p := Gen.prog) (s := ⟨l4, m, ro⟩) (i := 2) hl4_2)
          (EvE.var (p := Gen.prog) (s := ⟨l4, m, ro⟩) (i := 3) hl4_3)
      have hlnot42 : EvE Gen.prog ⟨l4, m, ro⟩
          (.un .lnot IntTy.i32 (.call 42 [(.var 0), (.var 1), (.var 2), (.var 3)]))
          (boolVal (!(Validate.accessorBVOk mo a))) :=
        evLnotBool l4 m ro _ _ (by simpa [boolVal] using hcall42)
      have hcall44 : EvE Gen.prog ⟨l4, m, ro⟩
          (.call 44 [(.var 0), (.var 1), (.var 4)])
          (.int IntTy.i32 (if Validate.sparseOk mo a then 1 else 0)) :=
        evCallAccessorSparseOk l4 m ro mp mq mblk bvbase bvblk ap aq ablk mo a elem
          (.var 0) (.var 1) (.var 4) hl4_0 hm hmblk hbvptr hbvbase hbvcount
          hbvlen hbvs hl4_1 ha haend hsp_is hsp_count hsp_ict hsp_ibv hsp_ioff
          hsp_vbv hsp_voff hacount helemSize hmulLt
          (EvE.var (p := Gen.prog) (s := ⟨l4, m, ro⟩) (i := 0) hl4_0)
          (EvE.var (p := Gen.prog) (s := ⟨l4, m, ro⟩) (i := 1) hl4_1)
          (EvE.var (p := Gen.prog) (s := ⟨l4, m, ro⟩) (i := 4) hl4_4)
      have hlnot44 : EvE Gen.prog ⟨l4, m, ro⟩
          (.un .lnot IntTy.i32 (.call 44 [(.var 0), (.var 1), (.var 4)]))
          (boolVal (!(Validate.sparseOk mo a))) :=
        evLnotBool l4 m ro _ _ (by simpa [boolVal] using hcall44)
      have hncBool : decide ((0 : Int32) < nc) = true := by
        apply decide_eq_true_eq.mpr
        have h0t : (0 : Int32).toInt = 0 := rfl
        rw [int32_lt_iff_toInt, h0t]
        exact hncPos'
      -- lift helper
      have lift42 : ∀ (st : State) (o : Outcome),
          ExS Gen.prog ⟨l4, m, ro⟩ tail42 o st ->
          ExS Gen.prog ⟨loc, m, ro⟩ bodyStmt o st := by
        intro st o h42
        have h4 : ExS Gen.prog ⟨l3, m, ro⟩ tail4 o st := ExS.seq hset4 h42
        have hs : ExS Gen.prog ⟨l3, m, ro⟩ tailSize o st := ExS.seq hskipSize h4
        have h12 : ExS Gen.prog ⟨l2, m, ro⟩ (.seq call12 tailSize) o st :=
          ExS.seq hcall12Ex hs
        have h11 : ExS Gen.prog ⟨loc, m, ro⟩ afterCt o st :=
          ExS.seq hcall11Ex h12
        have h := ExS.seq hskipCt h11
        simpa [bodyStmt, afterCt, call11, call12, tailSize, sizeIte, tail4,
          set4Stmt] using h
      by_cases hbvok : Validate.accessorBVOk mo a = true
      · have hbvF : (!(Validate.accessorBVOk mo a)) = false := by simp [hbvok]
        have htr42 : truthy (boolVal (!(Validate.accessorBVOk mo a))) = .ok false := by
          simp [truthy_boolVal, hbvF]
        have hskip42 : ExS Gen.prog ⟨l4, m, ro⟩ ite42 .normal ⟨l4, m, ro⟩ :=
          ExS.ite (a := retZero) (b := .skip) (bc := false) hlnot42 htr42 ExS.skip
        by_cases hspok : Validate.sparseOk mo a = true
        · have hspF : (!(Validate.sparseOk mo a)) = false := by simp [hspok]
          have htr44 : truthy (boolVal (!(Validate.sparseOk mo a))) = .ok false := by
            simp [truthy_boolVal, hspF]
          have hskip44 : ExS Gen.prog ⟨l4, m, ro⟩ ite44 .normal ⟨l4, m, ro⟩ :=
            ExS.ite (a := retZero) (b := .skip) (bc := false) hlnot44 htr44 ExS.skip
          have hret1 : ExS Gen.prog ⟨l4, m, ro⟩ retOne
              (.ret (some (.int IntTy.i32 1))) ⟨l4, m, ro⟩ :=
            ExS.ret (EvE.const (v := .int IntTy.i32 1))
          have htail44 : ExS Gen.prog ⟨l4, m, ro⟩ tail44
              (.ret (some (.int IntTy.i32 1))) ⟨l4, m, ro⟩ := by
            have h := ExS.seq hskip44 hret1
            simpa [tail44, ite44] using h
          have htail42 : ExS Gen.prog ⟨l4, m, ro⟩ tail42
              (.ret (some (.int IntTy.i32 1))) ⟨l4, m, ro⟩ := by
            have h := ExS.seq hskip42 htail44
            simpa [tail42, ite42] using h
          have hwhole := lift42 ⟨l4, m, ro⟩ _ htail42
          have hspecT : Validate.accessorOk mo a = true := by
            unfold Validate.accessorOk
            simp [ct, ty, nc, hct, hncBool, hbvok, hspok]
          rw [show (if Validate.accessorOk mo a then (1 : Nat) else 0) = 1 by simp [hspecT]]
          exact ⟨⟨l4, m, ro⟩, hwhole, rfl⟩
        · have hspF : Validate.sparseOk mo a = false := Bool.eq_false_iff.mpr hspok
          have htr44 : truthy (boolVal (!(Validate.sparseOk mo a))) = .ok true := by
            simp [truthy_boolVal, hspF]
          have hret44 : ExS Gen.prog ⟨l4, m, ro⟩ ite44
              (.ret (some (.int IntTy.i32 0))) ⟨l4, m, ro⟩ :=
            ExS.ite (a := retZero) (b := .skip) (bc := true) hlnot44 htr44
              (ExS.ret (EvE.const (v := .int IntTy.i32 0)))
          have htail44 : ExS Gen.prog ⟨l4, m, ro⟩ tail44
              (.ret (some (.int IntTy.i32 0))) ⟨l4, m, ro⟩ := by
            have h := ExS.seq_ret (b := retOne) hret44
            simpa [tail44, ite44] using h
          have htail42 : ExS Gen.prog ⟨l4, m, ro⟩ tail42
              (.ret (some (.int IntTy.i32 0))) ⟨l4, m, ro⟩ := by
            have h := ExS.seq hskip42 htail44
            simpa [tail42, ite42] using h
          have hwhole := lift42 ⟨l4, m, ro⟩ _ htail42
          have hspecF : Validate.accessorOk mo a = false := by
            unfold Validate.accessorOk
            simp [ct, ty, nc, hct, hncBool, hbvok, hspF]
          rw [show (if Validate.accessorOk mo a then (1 : Nat) else 0) = 0 by simp [hspecF]]
          exact ⟨⟨l4, m, ro⟩, hwhole, rfl⟩
      · have hbvF : Validate.accessorBVOk mo a = false := Bool.eq_false_iff.mpr hbvok
        have htr42 : truthy (boolVal (!(Validate.accessorBVOk mo a))) = .ok true := by
          simp [truthy_boolVal, hbvF]
        have hret42 : ExS Gen.prog ⟨l4, m, ro⟩ ite42
            (.ret (some (.int IntTy.i32 0))) ⟨l4, m, ro⟩ :=
          ExS.ite (a := retZero) (b := .skip) (bc := true) hlnot42 htr42
            (ExS.ret (EvE.const (v := .int IntTy.i32 0)))
        have htail42 : ExS Gen.prog ⟨l4, m, ro⟩ tail42
            (.ret (some (.int IntTy.i32 0))) ⟨l4, m, ro⟩ := by
          have h := ExS.seq_ret (b := tail44) hret42
          simpa [tail42, ite42] using h
        have hwhole := lift42 ⟨l4, m, ro⟩ _ htail42
        have hspecF : Validate.accessorOk mo a = false := by
          unfold Validate.accessorOk
          simp [ct, ty, nc, hct, hncBool, hbvF]
        rw [show (if Validate.accessorOk mo a then (1 : Nat) else 0) = 0 by simp [hspecF]]
        exact ⟨⟨l4, m, ro⟩, hwhole, rfl⟩
  · have hctF : Validate.validAccessorCT ct = false := Bool.eq_false_iff.mpr hct
    have htr21 : truthy (boolVal (!(Validate.validAccessorCT ct))) = .ok true := by
      simp [truthy_boolVal, hctF]
    have hret21 : ExS Gen.prog ⟨loc, m, ro⟩ ctIte
        (.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ :=
      ExS.ite (a := retZero) (b := .skip) (bc := true) hlnot21 htr21
        (ExS.ret (EvE.const (v := .int IntTy.i32 0)))
    have hwhole : ExS Gen.prog ⟨loc, m, ro⟩ bodyStmt
        (.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ := by
      have h := ExS.seq_ret (b := afterCt) hret21
      simpa [bodyStmt, ctIte] using h
    have hspecF : Validate.accessorOk mo a = false := by
      unfold Validate.accessorOk
      simp [ct, ty, nc, hctF]
    rw [show (if Validate.accessorOk mo a then (1 : Nat) else 0) = 0 by simp [hspecF]]
    exact ⟨⟨loc, m, ro⟩, hwhole, rfl⟩

theorem evCallBufferOk (loc : Locals) (m : Mem) (ro : Bool) (e0 : Expr)
    (bp q : Nat) (blk : Block) (b : Buffer)
    (hm : m bp = some blk)
    (hblk : q + 40 ≤ blk.length)
    (hbyte : List.take 8 (List.drop (q + 16) blk) = encodeLE 8 b.byteLength.toNat)
    (hdata : List.take 8 (List.drop (q + 32) blk) = encodeLE 8 b.dataCount.toNat)
    (he0 : EvE Gen.prog ⟨loc, m, ro⟩ e0 (.ptr bp q)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.call 40 [e0])
      (.int IntTy.i32 (if Validate.bufferOk b then 1 else 0)) := by
  let vs : List Val := [.ptr bp q]
  have hfl : frameLocals Gen.tg3__buffer_ok.params vs 0 = some (.ptr bp q) := rfl
  have hbody := buffer_ok_correct
    (loc := frameLocals Gen.tg3__buffer_ok.params vs)
    (m := m) (ro := true) bp q blk b hfl hm hblk hbyte hdata
  exact EvE.call (f := 40) (args := [e0]) (vs := vs)
    (fn := Gen.tg3__buffer_ok) (s' := _)
    (EvArgs.cons he0 EvArgs.nil) rfl rfl hbody

theorem evCallBufferViewOk (loc : Locals) (m : Mem) (ro : Bool) (e0 e1 : Expr)
    (mp mq : Nat) (mblk : Block) (bvbp bvq : Nat) (bvblk : Block)
    (mo : Model) (bv : BufferView) (bbase : Loc) (bblk : Block)
    (hm : m mp = some mblk)
    (hmblk : mq + 52 ≤ mblk.length)
    (hbptr : 0 < mo.buffers.length → List.take 8 (List.drop (mq + 40) mblk) =
      encodeLE 8 (ptrPack (.ptr bbase.b bbase.o)))
    (hbbase : bbase.Ok)
    (hbcount : List.take 4 (List.drop (mq + 48) mblk) =
      encodeLE 4 mo.buffers.length)
    (hblen : mo.buffers.length < 4294967296)
    (hbufs : BufArrayAt m bbase bblk mo.buffers)
    (hbvblk : m bvbp = some bvblk)
    (hbvend : bvq + 40 ≤ bvblk.length)
    (hbvb : List.take 4 (List.drop (bvq + 16) bvblk) =
      encodeLE 4 (GlTF.wrap32 bv.buffer))
    (hbvo : List.take 8 (List.drop (bvq + 24) bvblk) =
      encodeLE 8 bv.byteOffset.toNat)
    (hbvl : List.take 8 (List.drop (bvq + 32) bvblk) =
      encodeLE 8 bv.byteLength.toNat)
    (he0 : EvE Gen.prog ⟨loc, m, ro⟩ e0 (.ptr mp mq))
    (he1 : EvE Gen.prog ⟨loc, m, ro⟩ e1 (.ptr bvbp bvq)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.call 41 [e0, e1])
      (.int IntTy.i32 (if Validate.bufferViewOk mo bv then 1 else 0)) := by
  let vs : List Val := [.ptr mp mq, .ptr bvbp bvq]
  have hfl0 : frameLocals Gen.tg3__buffer_view_ok.params vs 0 = some (.ptr mp mq) := rfl
  have hfl1 : frameLocals Gen.tg3__buffer_view_ok.params vs 1 = some (.ptr bvbp bvq) := rfl
  obtain ⟨s', hex, _⟩ := buffer_view_ok_correct
    (loc := frameLocals Gen.tg3__buffer_view_ok.params vs)
    (m := m) (ro := true) mp mq mblk bvbp bvq bvblk mo bv bbase bblk
    hfl0 hm hmblk hbptr hbbase hbcount hblen hbufs
    hfl1 hbvblk hbvend hbvb hbvo hbvl
  exact EvE.call (f := 41) (args := [e0, e1]) (vs := vs)
    (fn := Gen.tg3__buffer_view_ok) (s' := s')
    (EvArgs.cons he0 (EvArgs.cons he1 EvArgs.nil)) rfl rfl hex

theorem evCallAccessorOk (loc : Locals) (m : Mem) (ro : Bool) (e0 e1 : Expr)
    (mp mq : Nat) (mblk : Block) (bvbase : Loc) (bvblk : Block)
    (ap aq : Nat) (ablk : Block) (mo : Model) (a : Accessor)
    (hm : m mp = some mblk)
    (hmblk : mq + 68 ≤ mblk.length)
    (hbvptr : 0 < mo.bufferViews.length → List.take 8 (List.drop (mq + 56) mblk) =
      encodeLE 8 (ptrPack (.ptr bvbase.b bvbase.o)))
    (hbvbase : bvbase.Ok)
    (hbvcount : List.take 4 (List.drop (mq + 64) mblk) =
      encodeLE 4 mo.bufferViews.length)
    (hbvlen : mo.bufferViews.length < 4294967296)
    (hbvs : BVArrayAt m bvbase bvblk mo.bufferViews)
    (ha : m ap = some ablk)
    (haend : aq + 200 ≤ ablk.length)
    (hctField : List.take 4 (List.drop (aq + 36) ablk) =
      encodeLE 4 (GlTF.wrap32 a.componentType))
    (htyField : List.take 4 (List.drop (aq + 48) ablk) =
      encodeLE 4 (GlTF.wrap32 a.type))
    (hafield : List.take 4 (List.drop (aq + 16) ablk) =
      encodeLE 4 (GlTF.wrap32 a.bufferView))
    (habo : List.take 8 (List.drop (aq + 24) ablk) =
      encodeLE 8 a.byteOffset.toNat)
    (hacount : List.take 8 (List.drop (aq + 40) ablk) =
      encodeLE 8 a.count.toNat)
    (hsp_is : List.take 4 (List.drop (aq + 92) ablk) =
      encodeLE 4 (GlTF.wrap32 a.sparse.isSparse))
    (hsp_count : List.take 4 (List.drop (aq + 88) ablk) =
      encodeLE 4 (GlTF.wrap32 a.sparse.count))
    (hsp_ict : List.take 4 (List.drop (aq + 108) ablk) =
      encodeLE 4 (GlTF.wrap32 a.sparse.indices.componentType))
    (hsp_ibv : List.take 4 (List.drop (aq + 104) ablk) =
      encodeLE 4 (GlTF.wrap32 a.sparse.indices.bufferView))
    (hsp_ioff : List.take 8 (List.drop (aq + 96) ablk) =
      encodeLE 8 a.sparse.indices.byteOffset.toNat)
    (hsp_vbv : List.take 4 (List.drop (aq + 184) ablk) =
      encodeLE 4 (GlTF.wrap32 a.sparse.values.bufferView))
    (hsp_voff : List.take 8 (List.drop (aq + 192) ablk) =
      encodeLE 8 a.sparse.values.byteOffset.toNat)
    (he0 : EvE Gen.prog ⟨loc, m, ro⟩ e0 (.ptr mp mq))
    (he1 : EvE Gen.prog ⟨loc, m, ro⟩ e1 (.ptr ap aq)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.call 48 [e0, e1])
      (.int IntTy.i32 (if Validate.accessorOk mo a then 1 else 0)) := by
  let vs : List Val := [.ptr mp mq, .ptr ap aq]
  have hfl0 : frameLocals Gen.tg3__accessor_ok.params vs 0 = some (.ptr mp mq) := rfl
  have hfl1 : frameLocals Gen.tg3__accessor_ok.params vs 1 = some (.ptr ap aq) := rfl
  obtain ⟨s', hex, _⟩ := accessor_ok_correct
    (loc := frameLocals Gen.tg3__accessor_ok.params vs)
    (m := m) (ro := true) mp mq mblk bvbase bvblk ap aq ablk mo a
    hfl0 hm hmblk hbvptr hbvbase hbvcount hbvlen hbvs hfl1 ha haend
    hctField htyField hafield habo hacount hsp_is hsp_count hsp_ict hsp_ibv
    hsp_ioff hsp_vbv hsp_voff
  exact EvE.call (f := 48) (args := [e0, e1]) (vs := vs)
    (fn := Gen.tg3__accessor_ok) (s' := s')
    (EvArgs.cons he0 (EvArgs.cons he1 EvArgs.nil)) rfl rfl hex

structure AccArrayAt (m : Mem) (base : Loc) (blk : Block) (accs : List Accessor) : Prop where
  hm : m base.b = some blk
  hbnd : ∀ i (hi : i < accs.length), base.o + i * 416 + 200 ≤ blk.length
  hamap : ∀ i (hi : i < accs.length),
    (List.take 4 (List.drop (base.o + i * 416 + 16) blk) = encodeLE 4 (GlTF.wrap32 accs[i].bufferView)) ∧
    (List.take 8 (List.drop (base.o + i * 416 + 24) blk) = encodeLE 8 accs[i].byteOffset.toNat) ∧
    (List.take 4 (List.drop (base.o + i * 416 + 36) blk) = encodeLE 4 (GlTF.wrap32 accs[i].componentType)) ∧
    (List.take 8 (List.drop (base.o + i * 416 + 40) blk) = encodeLE 8 accs[i].count.toNat) ∧
    (List.take 4 (List.drop (base.o + i * 416 + 48) blk) = encodeLE 4 (GlTF.wrap32 accs[i].type)) ∧
    (List.take 4 (List.drop (base.o + i * 416 + 92) blk) = encodeLE 4 (GlTF.wrap32 accs[i].sparse.isSparse)) ∧
    (List.take 4 (List.drop (base.o + i * 416 + 88) blk) = encodeLE 4 (GlTF.wrap32 accs[i].sparse.count)) ∧
    (List.take 4 (List.drop (base.o + i * 416 + 108) blk) = encodeLE 4 (GlTF.wrap32 accs[i].sparse.indices.componentType)) ∧
    (List.take 4 (List.drop (base.o + i * 416 + 104) blk) = encodeLE 4 (GlTF.wrap32 accs[i].sparse.indices.bufferView)) ∧
    (List.take 8 (List.drop (base.o + i * 416 + 96) blk) = encodeLE 8 accs[i].sparse.indices.byteOffset.toNat) ∧
    (List.take 4 (List.drop (base.o + i * 416 + 184) blk) = encodeLE 4 (GlTF.wrap32 accs[i].sparse.values.bufferView)) ∧
    (List.take 8 (List.drop (base.o + i * 416 + 192) blk) = encodeLE 8 accs[i].sparse.values.byteOffset.toNat)

def rangeLoopStepStmt : Stmt :=
  (.set 1 (.cast IntTy.u32 (.bin .add (some IntTy.u32)
    (.cast IntTy.u32 (.var 1)) (.const (.int IntTy.u32 1)))))

theorem rangeLoopStep_exs (loc : Locals) (m : Mem) (ro : Bool) (i : Nat)
    (hi32 : i < 4294967296) (hnext : i + 1 < 4294967296)
    (h1 : loc 1 = some (.int IntTy.u32 i)) :
    ExS Gen.prog ⟨loc, m, ro⟩ rangeLoopStepStmt .normal
      ⟨loc.upd 1 (.int IntTy.u32 (i + 1)), m, ro⟩ := by
  have hcast1 : EvE Gen.prog ⟨loc, m, ro⟩ (.cast IntTy.u32 (.var 1))
      (.int IntTy.u32 i) :=
    EvE.cast (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 1) h1)
      (evalCast_u32_u32_of_lt i hi32)
  have hadd : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .add (some IntTy.u32) (.cast IntTy.u32 (.var 1))
        (.const (.int IntTy.u32 1)))
      (.int IntTy.u32 (i + 1)) :=
    EvE.bin hcast1 (EvE.const _)
      (evalBin_add_u32 i 1 hi32 (by decide) hnext)
  have hcast2 : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u32 (.bin .add (some IntTy.u32) (.cast IntTy.u32 (.var 1))
        (.const (.int IntTy.u32 1))))
      (.int IntTy.u32 (i + 1)) :=
    EvE.cast hadd (evalCast_u32_u32_of_lt (i + 1) hnext)
  exact ExS.set (i := 1) (v := .int IntTy.u32 (i + 1)) hcast2


theorem ranges_loop0_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block) (bbase : Loc) (bblk : Block) (mo : Model)
    (h0 : loc 0 = some (.ptr mp mq)) (hm : m mp = some mblk)
    (hmblk : mq + 52 ≤ mblk.length)
    (hbptr : 0 < mo.buffers.length → List.take 8 (List.drop (mq + 40) mblk) =
      encodeLE 8 (ptrPack (.ptr bbase.b bbase.o)))
    (hbbase : bbase.Ok)
    (hbcount : List.take 4 (List.drop (mq + 48) mblk) =
      encodeLE 4 mo.buffers.length)
    (hblen32 : mo.buffers.length < 4294967296)
    (hbufs : BufArrayAt m bbase bblk mo.buffers)
    (i : Nat) (hi : i ≤ mo.buffers.length) (hi32 : i < 4294967296)
    (h1 : loc 1 = some (.int IntTy.u32 i)) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__ranges_ok_loop0
      (if (mo.buffers.drop i).all Validate.bufferOk then .normal
       else .ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 0 = loc 0 := by
  have aux : ∀ (r i : Nat) (loc : Locals),
      mo.buffers.length - i = r -> i ≤ mo.buffers.length ->
      i < 4294967296 ->
      loc 0 = some (.ptr mp mq) -> loc 1 = some (.int IntTy.u32 i) ->
      ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__ranges_ok_loop0
        (if (mo.buffers.drop i).all Validate.bufferOk then .normal
         else .ret (some (.int IntTy.i32 0))) st' ∧
        st'.mem = m ∧ st'.locals 0 = loc 0 := by
    intro r
    induction r with
    | zero =>
      intro i loc hr hi hi32 hloc0 hloc1
      have hieq : i = mo.buffers.length := by omega
      have hdrop : mo.buffers.drop i = [] := by
        rw [hieq]
        exact List.drop_eq_nil_of_le (by omega)
      have hall : (mo.buffers.drop i).all Validate.bufferOk = true := by
        rw [hdrop]; simp
      let condE : Expr := .bin .lt (some IntTy.u32) (.var 1)
        (.load (.int IntTy.u32) (.field (.var 0) 48))
      have hcnt : EvE Gen.prog ⟨loc, m, ro⟩
          (.load (.int IntTy.u32) (.field (.var 0) 48))
          (.int IntTy.u32 mo.buffers.length) :=
        evFieldU32 loc m ro 0 mp mq mblk hloc0 hm 48 mo.buffers.length
          (by omega) hblen32 hbcount
      have hcond : EvE Gen.prog ⟨loc, m, ro⟩ condE
          (boolVal (decide (i < mo.buffers.length))) :=
        EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 1) hloc1) hcnt
          (evalBin_lt_u32 i mo.buffers.length hi32 hblen32)
      have hF : decide (i < mo.buffers.length) = false := by
        rw [hieq]; simp
      have htr : truthy (boolVal (decide (i < mo.buffers.length))) = .ok false := by
        simp [truthy_boolVal, hF]
      have hbody : ExS Gen.prog ⟨loc, m, ro⟩
          (.ite condE
            (.ite (.un .lnot IntTy.i32 (.call 40 [
              (.index (.load .ptr (.field (.var 0) 40)) (.var 1) 128)]))
              (.ret (some (.const (.int IntTy.i32 0)))) .skip)
            .brk)
          .brk ⟨loc, m, ro⟩ :=
        ExS.ite (a := _) (b := .brk) (bc := false) hcond htr ExS.brk
      have hloop : ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__ranges_ok_loop0
          .normal ⟨loc, m, ro⟩ := by
        have h := ExS.loop_brk (body := _) (step := rangeLoopStepStmt) hbody
        exact h
      rw [if_pos hall]
      refine ⟨⟨loc, m, ro⟩, ?_, rfl, ?_⟩
      · simpa [condE] using hloop
      · rfl
    | succ r ih =>
      intro i loc hr hi hi32 hloc0 hloc1
      have hilt : i < mo.buffers.length := by omega
      have hnext : i + 1 < 4294967296 := by omega
      let condE : Expr := .bin .lt (some IntTy.u32) (.var 1)
        (.load (.int IntTy.u32) (.field (.var 0) 48))
      have hcnt : EvE Gen.prog ⟨loc, m, ro⟩
          (.load (.int IntTy.u32) (.field (.var 0) 48))
          (.int IntTy.u32 mo.buffers.length) :=
        evFieldU32 loc m ro 0 mp mq mblk hloc0 hm 48 mo.buffers.length
          (by omega) hblen32 hbcount
      have hcond : EvE Gen.prog ⟨loc, m, ro⟩ condE
          (boolVal (decide (i < mo.buffers.length))) :=
        EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 1) hloc1) hcnt
          (evalBin_lt_u32 i mo.buffers.length hi32 hblen32)
      have hcondT : truthy (boolVal (decide (i < mo.buffers.length))) = .ok true := by
        simp [truthy_boolVal, decide_eq_true_eq.mpr hilt]
      have hbase : EvE Gen.prog ⟨loc, m, ro⟩
          (.load .ptr (.field (.var 0) 40)) (.ptr bbase.b bbase.o) :=
        evLoadPtrQ loc m ro 0 mp mq mblk hloc0 hm 40 bbase (by omega) hbbase (hbptr (by omega))
      have hidx : EvE Gen.prog ⟨loc, m, ro⟩
          (.index (.load .ptr (.field (.var 0) 40)) (.var 1) 128)
          (.ptr bbase.b (bbase.o + i * 128)) := by
        have h := evIndexPtrVar loc m ro 1 bbase.b bbase.o i bblk
          (.load .ptr (.field (.var 0) 40)) 128 hbase hloc1
          (by have := hbufs.hbnd i hilt; omega) hbufs.hm
        simpa using h
      let b : Buffer := mo.buffers[i]'hilt
      have hcall : EvE Gen.prog ⟨loc, m, ro⟩
          (.call 40 [(.index (.load .ptr (.field (.var 0) 40)) (.var 1) 128)])
          (.int IntTy.i32 (if Validate.bufferOk b then 1 else 0)) :=
        evCallBufferOk loc m ro _ bbase.b (bbase.o + i * 128) bblk b hbufs.hm
          (by have := hbufs.hbnd i hilt; omega)
          (by simpa [b] using hbufs.hbyte i hilt)
          (by simpa [b] using hbufs.hdata i hilt) hidx
      have hlnot : EvE Gen.prog ⟨loc, m, ro⟩
          (.un .lnot IntTy.i32 (.call 40 [
            (.index (.load .ptr (.field (.var 0) 40)) (.var 1) 128)]))
          (boolVal (!(Validate.bufferOk b))) :=
        evLnotBool loc m ro _ _ (by simpa [boolVal] using hcall)
      by_cases hbok : Validate.bufferOk b = true
      · have hokF : (!(Validate.bufferOk b)) = false := by simp [hbok]
        have htr : truthy (boolVal (!(Validate.bufferOk b))) = .ok false := by
          simp [truthy_boolVal, hokF]
        have hinner : ExS Gen.prog ⟨loc, m, ro⟩
            (.ite (.un .lnot IntTy.i32 (.call 40 [
              (.index (.load .ptr (.field (.var 0) 40)) (.var 1) 128)]))
              (.ret (some (.const (.int IntTy.i32 0)))) .skip)
            .normal ⟨loc, m, ro⟩ :=
          ExS.ite (a := _) (b := .skip) (bc := false) hlnot htr ExS.skip
        have hbody : ExS Gen.prog ⟨loc, m, ro⟩
            (.ite condE
              (.ite (.un .lnot IntTy.i32 (.call 40 [
                (.index (.load .ptr (.field (.var 0) 40)) (.var 1) 128)]))
                (.ret (some (.const (.int IntTy.i32 0)))) .skip)
              .brk) .normal ⟨loc, m, ro⟩ :=
          ExS.ite (a := _) (b := .brk) (bc := true) hcond hcondT hinner
        have hstep : ExS Gen.prog ⟨loc, m, ro⟩ rangeLoopStepStmt .normal
            ⟨loc.upd 1 (.int IntTy.u32 (i + 1)), m, ro⟩ :=
          rangeLoopStep_exs loc m ro i hi32 hnext hloc1
        have hloc0' : loc.upd 1 (.int IntTy.u32 (i + 1)) 0 = some (.ptr mp mq) := by
          simpa [Locals.upd] using hloc0
        have hloc1' : loc.upd 1 (.int IntTy.u32 (i + 1)) 1 =
            some (.int IntTy.u32 (i + 1)) := by simp [Locals.upd]
        have hr' : mo.buffers.length - (i + 1) = r := by omega
        have hi' : i + 1 ≤ mo.buffers.length := by omega
        have hi32' : i + 1 < 4294967296 := hnext
        obtain ⟨stT, hloopT, hmemT, hloc0T⟩ :=
          ih (i + 1) (loc.upd 1 (.int IntTy.u32 (i + 1))) hr' hi' hi32' hloc0' hloc1'
        have hdrop : mo.buffers.drop i = b :: mo.buffers.drop (i + 1) := by
          have := List.drop_eq_getElem_cons (l := mo.buffers) (i := i) (h := hilt)
          simp [b]
        have hallEq : (mo.buffers.drop i).all Validate.bufferOk =
            (Validate.bufferOk b && (mo.buffers.drop (i + 1)).all Validate.bufferOk) := by
          rw [hdrop, List.all_cons]
        have hloop : ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__ranges_ok_loop0
            (if (mo.buffers.drop i).all Validate.bufferOk then .normal
             else .ret (some (.int IntTy.i32 0))) stT := by
          by_cases htail : (mo.buffers.drop (i + 1)).all Validate.bufferOk = true
          · have hallT : (mo.buffers.drop i).all Validate.bufferOk = true := by
              rw [hallEq, hbok, htail]; simp
            have hrecOut : ExS Gen.prog ⟨loc.upd 1 (.int IntTy.u32 (i + 1)), m, ro⟩
                Gen.tg3__ranges_ok_loop0 .normal stT := by
              simpa [htail] using hloopT
            rw [if_pos hallT]
            have h := ExS.loop_next (body := _) (step := rangeLoopStepStmt)
              hbody (Or.inl rfl) hstep hrecOut
            exact h
          · have htailF : (mo.buffers.drop (i + 1)).all Validate.bufferOk = false :=
              Bool.eq_false_iff.mpr htail
            have hallF : (mo.buffers.drop i).all Validate.bufferOk = false := by
              rw [hallEq, hbok, htailF]; simp
            have hrecOut : ExS Gen.prog ⟨loc.upd 1 (.int IntTy.u32 (i + 1)), m, ro⟩
                Gen.tg3__ranges_ok_loop0
                (.ret (some (.int IntTy.i32 0))) stT := by
              simpa [htailF] using hloopT
            rw [if_neg (by simp [hallF])]
            have h := ExS.loop_next (body := _) (step := rangeLoopStepStmt)
              hbody (Or.inl rfl) hstep hrecOut
            exact h
        have hloc0T' : stT.locals 0 = loc 0 := by
          rw [hloc0T]
          simp [Locals.upd, hloc0]
        exact ⟨stT, hloop, hmemT, hloc0T'⟩
      · have hbokF : Validate.bufferOk b = false := Bool.eq_false_iff.mpr hbok
        have htr : truthy (boolVal (!(Validate.bufferOk b))) = .ok true := by
          simp [truthy_boolVal, hbokF]
        have hinner : ExS Gen.prog ⟨loc, m, ro⟩
            (.ite (.un .lnot IntTy.i32 (.call 40 [
              (.index (.load .ptr (.field (.var 0) 40)) (.var 1) 128)]))
              (.ret (some (.const (.int IntTy.i32 0)))) .skip)
            (.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ :=
          ExS.ite (a := _) (b := .skip) (bc := true) hlnot htr
            (ExS.ret (EvE.const (v := .int IntTy.i32 0)))
        have hbody : ExS Gen.prog ⟨loc, m, ro⟩
            (.ite condE
              (.ite (.un .lnot IntTy.i32 (.call 40 [
                (.index (.load .ptr (.field (.var 0) 40)) (.var 1) 128)]))
                (.ret (some (.const (.int IntTy.i32 0)))) .skip)
              .brk) (.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ :=
          ExS.ite (a := _) (b := .brk) (bc := true) hcond hcondT hinner
        have hdrop : mo.buffers.drop i = b :: mo.buffers.drop (i + 1) := by
          have := List.drop_eq_getElem_cons (l := mo.buffers) (i := i) (h := hilt)
          simp [b]
        have hallEq : (mo.buffers.drop i).all Validate.bufferOk =
            (Validate.bufferOk b && (mo.buffers.drop (i + 1)).all Validate.bufferOk) := by
          rw [hdrop, List.all_cons]
        have hallF : (mo.buffers.drop i).all Validate.bufferOk = false := by
          rw [hallEq, hbokF]; simp
        rw [if_neg (by simp [hallF])]
        have h := ExS.loop_ret (body := _) (step := rangeLoopStepStmt)
          (v := some (.int IntTy.i32 0)) hbody
        refine ⟨⟨loc, m, ro⟩, ?_, rfl, ?_⟩
        · exact h
        · rfl
  exact aux (mo.buffers.length - i) i loc rfl hi hi32 h0 h1


theorem ranges_loop1_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block) (bbase : Loc) (bblk : Block)
    (bvbase : Loc) (bvblk : Block) (mo : Model)
    (h0 : loc 0 = some (.ptr mp mq)) (hm : m mp = some mblk)
    (hmblk : mq + 68 ≤ mblk.length)
    (hbptr : 0 < mo.buffers.length → List.take 8 (List.drop (mq + 40) mblk) =
      encodeLE 8 (ptrPack (.ptr bbase.b bbase.o)))
    (hbbase : bbase.Ok)
    (hbcount : List.take 4 (List.drop (mq + 48) mblk) =
      encodeLE 4 mo.buffers.length)
    (hblen32 : mo.buffers.length < 4294967296)
    (hbufs : BufArrayAt m bbase bblk mo.buffers)
    (hvptr : 0 < mo.bufferViews.length → List.take 8 (List.drop (mq + 56) mblk) =
      encodeLE 8 (ptrPack (.ptr bvbase.b bvbase.o)))
    (hvbase : bvbase.Ok)
    (hvcount : List.take 4 (List.drop (mq + 64) mblk) =
      encodeLE 4 mo.bufferViews.length)
    (hvlen32 : mo.bufferViews.length < 4294967296)
    (hbvs : BVArrayAt m bvbase bvblk mo.bufferViews)
    (i : Nat) (hi : i ≤ mo.bufferViews.length) (hi32 : i < 4294967296)
    (h1 : loc 1 = some (.int IntTy.u32 i)) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__ranges_ok_loop1
      (if (mo.bufferViews.drop i).all (Validate.bufferViewOk mo) then .normal
       else .ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 0 = loc 0 := by
  have aux : ∀ (r i : Nat) (loc : Locals),
      mo.bufferViews.length - i = r -> i ≤ mo.bufferViews.length ->
      i < 4294967296 ->
      loc 0 = some (.ptr mp mq) -> loc 1 = some (.int IntTy.u32 i) ->
      ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__ranges_ok_loop1
        (if (mo.bufferViews.drop i).all (Validate.bufferViewOk mo) then .normal
         else .ret (some (.int IntTy.i32 0))) st' ∧
        st'.mem = m ∧ st'.locals 0 = loc 0 := by
    intro r
    induction r with
    | zero =>
      intro i loc hr hi hi32 hloc0 hloc1
      have hieq : i = mo.bufferViews.length := by omega
      have hdrop : mo.bufferViews.drop i = [] := by
        rw [hieq]; exact List.drop_eq_nil_of_le (by omega)
      have hall : (mo.bufferViews.drop i).all (Validate.bufferViewOk mo) = true := by
        rw [hdrop]; simp
      let condE : Expr := .bin .lt (some IntTy.u32) (.var 1)
        (.load (.int IntTy.u32) (.field (.var 0) 64))
      have hcnt : EvE Gen.prog ⟨loc, m, ro⟩
          (.load (.int IntTy.u32) (.field (.var 0) 64))
          (.int IntTy.u32 mo.bufferViews.length) :=
        evFieldU32 loc m ro 0 mp mq mblk hloc0 hm 64 mo.bufferViews.length
          (by omega) hvlen32 hvcount
      have hcond : EvE Gen.prog ⟨loc, m, ro⟩ condE
          (boolVal (decide (i < mo.bufferViews.length))) :=
        EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 1) hloc1) hcnt
          (evalBin_lt_u32 i mo.bufferViews.length hi32 hvlen32)
      have hF : decide (i < mo.bufferViews.length) = false := by
        rw [hieq]; simp
      have htr : truthy (boolVal (decide (i < mo.bufferViews.length))) = .ok false := by
        simp [truthy_boolVal, hF]
      have hbody : ExS Gen.prog ⟨loc, m, ro⟩
          (.ite condE
            (.ite (.un .lnot IntTy.i32 (.call 41 [
              (.var 0),
              (.index (.load .ptr (.field (.var 0) 56)) (.var 1) 128)]))
              (.ret (some (.const (.int IntTy.i32 0)))) .skip)
            .brk)
          .brk ⟨loc, m, ro⟩ :=
        ExS.ite (a := _) (b := .brk) (bc := false) hcond htr ExS.brk
      have hloop : ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__ranges_ok_loop1
          .normal ⟨loc, m, ro⟩ := by
        have h := ExS.loop_brk (body := _) (step := rangeLoopStepStmt) hbody
        exact h
      rw [if_pos hall]
      refine ⟨⟨loc, m, ro⟩, ?_, rfl, ?_⟩
      · simpa [condE] using hloop
      · rfl
    | succ r ih =>
      intro i loc hr hi hi32 hloc0 hloc1
      have hilt : i < mo.bufferViews.length := by omega
      have hnext : i + 1 < 4294967296 := by omega
      let condE : Expr := .bin .lt (some IntTy.u32) (.var 1)
        (.load (.int IntTy.u32) (.field (.var 0) 64))
      have hcnt : EvE Gen.prog ⟨loc, m, ro⟩
          (.load (.int IntTy.u32) (.field (.var 0) 64))
          (.int IntTy.u32 mo.bufferViews.length) :=
        evFieldU32 loc m ro 0 mp mq mblk hloc0 hm 64 mo.bufferViews.length
          (by omega) hvlen32 hvcount
      have hcond : EvE Gen.prog ⟨loc, m, ro⟩ condE
          (boolVal (decide (i < mo.bufferViews.length))) :=
        EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 1) hloc1) hcnt
          (evalBin_lt_u32 i mo.bufferViews.length hi32 hvlen32)
      have hcondT : truthy (boolVal (decide (i < mo.bufferViews.length))) = .ok true := by
        simp [truthy_boolVal, decide_eq_true_eq.mpr hilt]
      have hbase : EvE Gen.prog ⟨loc, m, ro⟩
          (.load .ptr (.field (.var 0) 56)) (.ptr bvbase.b bvbase.o) :=
        evLoadPtrQ loc m ro 0 mp mq mblk hloc0 hm 56 bvbase (by omega) hvbase (hvptr (by omega))
      have hidx : EvE Gen.prog ⟨loc, m, ro⟩
          (.index (.load .ptr (.field (.var 0) 56)) (.var 1) 128)
          (.ptr bvbase.b (bvbase.o + i * 128)) := by
        have h := evIndexPtrVar loc m ro 1 bvbase.b bvbase.o i bvblk
          (.load .ptr (.field (.var 0) 56)) 128 hbase hloc1
          (by have := hbvs.hbnd i hilt; omega) hbvs.hm
        simpa using h
      let bv : BufferView := mo.bufferViews[i]'hilt
      have hcall : EvE Gen.prog ⟨loc, m, ro⟩
          (.call 41 [(.var 0), (.index (.load .ptr (.field (.var 0) 56)) (.var 1) 128)])
          (.int IntTy.i32 (if Validate.bufferViewOk mo bv then 1 else 0)) :=
        evCallBufferViewOk loc m ro (.var 0)
          (.index (.load .ptr (.field (.var 0) 56)) (.var 1) 128)
          mp mq mblk bvbase.b (bvbase.o + i * 128) bvblk mo bv bbase bblk hm (by omega)
          hbptr hbbase hbcount hblen32 hbufs hbvs.hm
          (by have := hbvs.hbnd i hilt; omega)
          (by simpa [bv] using hbvs.hbuf i hilt)
          (by simpa [bv] using hbvs.hoff i hilt)
          (by simpa [bv] using hbvs.hlen i hilt)
          (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 0) hloc0) hidx
      have hlnot : EvE Gen.prog ⟨loc, m, ro⟩
          (.un .lnot IntTy.i32 (.call 41 [
            (.var 0),
            (.index (.load .ptr (.field (.var 0) 56)) (.var 1) 128)]))
          (boolVal (!(Validate.bufferViewOk mo bv))) :=
        evLnotBool loc m ro _ _ (by simpa [boolVal] using hcall)
      by_cases hok : Validate.bufferViewOk mo bv = true
      · have hokF : (!(Validate.bufferViewOk mo bv)) = false := by simp [hok]
        have htr : truthy (boolVal (!(Validate.bufferViewOk mo bv))) = .ok false := by
          simp [truthy_boolVal, hokF]
        have hinner : ExS Gen.prog ⟨loc, m, ro⟩
            (.ite (.un .lnot IntTy.i32 (.call 41 [
              (.var 0),
              (.index (.load .ptr (.field (.var 0) 56)) (.var 1) 128)]))
              (.ret (some (.const (.int IntTy.i32 0)))) .skip)
            .normal ⟨loc, m, ro⟩ :=
          ExS.ite (a := _) (b := .skip) (bc := false) hlnot htr ExS.skip
        have hbody : ExS Gen.prog ⟨loc, m, ro⟩
            (.ite condE
              (.ite (.un .lnot IntTy.i32 (.call 41 [
                (.var 0),
                (.index (.load .ptr (.field (.var 0) 56)) (.var 1) 128)]))
                (.ret (some (.const (.int IntTy.i32 0)))) .skip)
              .brk) .normal ⟨loc, m, ro⟩ :=
          ExS.ite (a := _) (b := .brk) (bc := true) hcond hcondT hinner
        have hstep : ExS Gen.prog ⟨loc, m, ro⟩ rangeLoopStepStmt .normal
            ⟨loc.upd 1 (.int IntTy.u32 (i + 1)), m, ro⟩ :=
          rangeLoopStep_exs loc m ro i hi32 hnext hloc1
        have hloc0' : loc.upd 1 (.int IntTy.u32 (i + 1)) 0 = some (.ptr mp mq) := by
          simpa [Locals.upd] using hloc0
        have hloc1' : loc.upd 1 (.int IntTy.u32 (i + 1)) 1 =
            some (.int IntTy.u32 (i + 1)) := by simp [Locals.upd]
        have hr' : mo.bufferViews.length - (i + 1) = r := by omega
        have hi' : i + 1 ≤ mo.bufferViews.length := by omega
        have hi32' : i + 1 < 4294967296 := hnext
        obtain ⟨stT, hloopT, hmemT, hloc0T⟩ :=
          ih (i + 1) (loc.upd 1 (.int IntTy.u32 (i + 1))) hr' hi' hi32' hloc0' hloc1'
        have hdrop : mo.bufferViews.drop i = bv :: mo.bufferViews.drop (i + 1) := by
          have := List.drop_eq_getElem_cons (l := mo.bufferViews) (i := i) (h := hilt)
          simp [bv]
        have hallEq : (mo.bufferViews.drop i).all (Validate.bufferViewOk mo) =
            (Validate.bufferViewOk mo bv &&
              (mo.bufferViews.drop (i + 1)).all (Validate.bufferViewOk mo)) := by
          rw [hdrop, List.all_cons]
        have hloop : ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__ranges_ok_loop1
            (if (mo.bufferViews.drop i).all (Validate.bufferViewOk mo) then .normal
             else .ret (some (.int IntTy.i32 0))) stT := by
          by_cases htail : (mo.bufferViews.drop (i + 1)).all (Validate.bufferViewOk mo) = true
          · have hallT : (mo.bufferViews.drop i).all (Validate.bufferViewOk mo) = true := by
              rw [hallEq, hok, htail]; simp
            have hrecOut : ExS Gen.prog ⟨loc.upd 1 (.int IntTy.u32 (i + 1)), m, ro⟩
                Gen.tg3__ranges_ok_loop1 .normal stT := by
              simpa [htail] using hloopT
            rw [if_pos hallT]
            have h := ExS.loop_next (body := _) (step := rangeLoopStepStmt)
              hbody (Or.inl rfl) hstep hrecOut
            exact h
          · have htailF : (mo.bufferViews.drop (i + 1)).all (Validate.bufferViewOk mo) = false :=
              Bool.eq_false_iff.mpr htail
            have hallF : (mo.bufferViews.drop i).all (Validate.bufferViewOk mo) = false := by
              rw [hallEq, hok, htailF]; simp
            have hrecOut : ExS Gen.prog ⟨loc.upd 1 (.int IntTy.u32 (i + 1)), m, ro⟩
                Gen.tg3__ranges_ok_loop1
                (.ret (some (.int IntTy.i32 0))) stT := by
              simpa [htailF] using hloopT
            rw [if_neg (by simp [hallF])]
            have h := ExS.loop_next (body := _) (step := rangeLoopStepStmt)
              hbody (Or.inl rfl) hstep hrecOut
            exact h
        have hloc0T' : stT.locals 0 = loc 0 := by
          rw [hloc0T]
          simp [Locals.upd, hloc0]
        exact ⟨stT, hloop, hmemT, hloc0T'⟩
      · have hokF : Validate.bufferViewOk mo bv = false := Bool.eq_false_iff.mpr hok
        have htr : truthy (boolVal (!(Validate.bufferViewOk mo bv))) = .ok true := by
          simp [truthy_boolVal, hokF]
        have hinner : ExS Gen.prog ⟨loc, m, ro⟩
            (.ite (.un .lnot IntTy.i32 (.call 41 [
              (.var 0),
              (.index (.load .ptr (.field (.var 0) 56)) (.var 1) 128)]))
              (.ret (some (.const (.int IntTy.i32 0)))) .skip)
            (.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ :=
          ExS.ite (a := _) (b := .skip) (bc := true) hlnot htr
            (ExS.ret (EvE.const (v := .int IntTy.i32 0)))
        have hbody : ExS Gen.prog ⟨loc, m, ro⟩
            (.ite condE
              (.ite (.un .lnot IntTy.i32 (.call 41 [
                (.var 0),
                (.index (.load .ptr (.field (.var 0) 56)) (.var 1) 128)]))
                (.ret (some (.const (.int IntTy.i32 0)))) .skip)
              .brk) (.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ :=
          ExS.ite (a := _) (b := .brk) (bc := true) hcond hcondT hinner
        have hdrop : mo.bufferViews.drop i = bv :: mo.bufferViews.drop (i + 1) := by
          have := List.drop_eq_getElem_cons (l := mo.bufferViews) (i := i) (h := hilt)
          simp [bv]
        have hallEq : (mo.bufferViews.drop i).all (Validate.bufferViewOk mo) =
            (Validate.bufferViewOk mo bv &&
              (mo.bufferViews.drop (i + 1)).all (Validate.bufferViewOk mo)) := by
          rw [hdrop, List.all_cons]
        have hallF : (mo.bufferViews.drop i).all (Validate.bufferViewOk mo) = false := by
          rw [hallEq, hokF]; simp
        rw [if_neg (by simp [hallF])]
        have h := ExS.loop_ret (body := _) (step := rangeLoopStepStmt)
          (v := some (.int IntTy.i32 0)) hbody
        refine ⟨⟨loc, m, ro⟩, ?_, rfl, ?_⟩
        · exact h
        · rfl
  exact aux (mo.bufferViews.length - i) i loc rfl hi hi32 h0 h1


theorem ranges_loop2_exs
    (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block) (bvbase : Loc) (bvblk : Block)
    (accbase : Loc) (ablk : Block) (mo : Model)
    (h0 : loc 0 = some (.ptr mp mq)) (hm : m mp = some mblk)
    (hmblk : mq + 68 ≤ mblk.length)
    (hvptr : 0 < mo.bufferViews.length → List.take 8 (List.drop (mq + 56) mblk) =
      encodeLE 8 (ptrPack (.ptr bvbase.b bvbase.o)))
    (hvbase : bvbase.Ok)
    (hvcount : List.take 4 (List.drop (mq + 64) mblk) =
      encodeLE 4 mo.bufferViews.length)
    (hvlen32 : mo.bufferViews.length < 4294967296)
    (hbvs : BVArrayAt m bvbase bvblk mo.bufferViews)
    (haptr : 0 < mo.accessors.length → List.take 8 (List.drop (mq + 8) mblk) =
      encodeLE 8 (ptrPack (.ptr accbase.b accbase.o)))
    (habase : accbase.Ok)
    (hacount : List.take 4 (List.drop (mq + 16) mblk) =
      encodeLE 4 mo.accessors.length)
    (halen32 : mo.accessors.length < 4294967296)
    (haccs : AccArrayAt m accbase ablk mo.accessors)
    (i : Nat) (hi : i ≤ mo.accessors.length) (hi32 : i < 4294967296)
    (h1 : loc 1 = some (.int IntTy.u32 i)) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__ranges_ok_loop2
      (if (mo.accessors.drop i).all (Validate.accessorOk mo) then .normal
       else .ret (some (.int IntTy.i32 0))) st' ∧
      st'.mem = m ∧ st'.locals 0 = loc 0 := by
  have aux : ∀ (r i : Nat) (loc : Locals),
      mo.accessors.length - i = r -> i ≤ mo.accessors.length ->
      i < 4294967296 ->
      loc 0 = some (.ptr mp mq) -> loc 1 = some (.int IntTy.u32 i) ->
      ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__ranges_ok_loop2
        (if (mo.accessors.drop i).all (Validate.accessorOk mo) then .normal
         else .ret (some (.int IntTy.i32 0))) st' ∧
        st'.mem = m ∧ st'.locals 0 = loc 0 := by
    intro r
    induction r with
    | zero =>
      intro i loc hr hi hi32 hloc0 hloc1
      have hieq : i = mo.accessors.length := by omega
      have hdrop : mo.accessors.drop i = [] := by
        rw [hieq]; exact List.drop_eq_nil_of_le (by omega)
      have hall : (mo.accessors.drop i).all (Validate.accessorOk mo) = true := by
        rw [hdrop]; simp
      let condE : Expr := .bin .lt (some IntTy.u32) (.var 1)
        (.load (.int IntTy.u32) (.field (.var 0) 16))
      have hcnt : EvE Gen.prog ⟨loc, m, ro⟩
          (.load (.int IntTy.u32) (.field (.var 0) 16))
          (.int IntTy.u32 mo.accessors.length) :=
        evFieldU32 loc m ro 0 mp mq mblk hloc0 hm 16 mo.accessors.length
          (by omega) halen32 hacount
      have hcond : EvE Gen.prog ⟨loc, m, ro⟩ condE
          (boolVal (decide (i < mo.accessors.length))) :=
        EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 1) hloc1) hcnt
          (evalBin_lt_u32 i mo.accessors.length hi32 halen32)
      have hF : decide (i < mo.accessors.length) = false := by
        rw [hieq]; simp
      have htr : truthy (boolVal (decide (i < mo.accessors.length))) = .ok false := by
        simp [truthy_boolVal, hF]
      have hbody : ExS Gen.prog ⟨loc, m, ro⟩
          (.ite condE
            (.ite (.un .lnot IntTy.i32 (.call 48 [
              (.var 0),
              (.index (.load .ptr (.field (.var 0) 8)) (.var 1) 416)]))
              (.ret (some (.const (.int IntTy.i32 0)))) .skip)
            .brk)
          .brk ⟨loc, m, ro⟩ :=
        ExS.ite (a := _) (b := .brk) (bc := false) hcond htr ExS.brk
      have hloop : ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__ranges_ok_loop2
          .normal ⟨loc, m, ro⟩ := by
        have h := ExS.loop_brk (body := _) (step := rangeLoopStepStmt) hbody
        exact h
      rw [if_pos hall]
      refine ⟨⟨loc, m, ro⟩, ?_, rfl, ?_⟩
      · simpa [condE] using hloop
      · rfl
    | succ r ih =>
      intro i loc hr hi hi32 hloc0 hloc1
      have hilt : i < mo.accessors.length := by omega
      have hnext : i + 1 < 4294967296 := by omega
      let condE : Expr := .bin .lt (some IntTy.u32) (.var 1)
        (.load (.int IntTy.u32) (.field (.var 0) 16))
      have hcnt : EvE Gen.prog ⟨loc, m, ro⟩
          (.load (.int IntTy.u32) (.field (.var 0) 16))
          (.int IntTy.u32 mo.accessors.length) :=
        evFieldU32 loc m ro 0 mp mq mblk hloc0 hm 16 mo.accessors.length
          (by omega) halen32 hacount
      have hcond : EvE Gen.prog ⟨loc, m, ro⟩ condE
          (boolVal (decide (i < mo.accessors.length))) :=
        EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 1) hloc1) hcnt
          (evalBin_lt_u32 i mo.accessors.length hi32 halen32)
      have hcondT : truthy (boolVal (decide (i < mo.accessors.length))) = .ok true := by
        simp [truthy_boolVal, decide_eq_true_eq.mpr hilt]
      have hbase : EvE Gen.prog ⟨loc, m, ro⟩
          (.load .ptr (.field (.var 0) 8)) (.ptr accbase.b accbase.o) :=
        evLoadPtrQ loc m ro 0 mp mq mblk hloc0 hm 8 accbase (by omega) habase (haptr (by omega))
      have hidx : EvE Gen.prog ⟨loc, m, ro⟩
          (.index (.load .ptr (.field (.var 0) 8)) (.var 1) 416)
          (.ptr accbase.b (accbase.o + i * 416)) := by
        have h := evIndexPtrVar loc m ro 1 accbase.b accbase.o i ablk
          (.load .ptr (.field (.var 0) 8)) 416 hbase hloc1
          (by have := haccs.hbnd i hilt; omega) haccs.hm
        simpa using h
      let a : Accessor := mo.accessors[i]'hilt
      rcases haccs.hamap i hilt with
        ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11⟩
      have hctF : List.take 4 (List.drop (accbase.o + i * 416 + 36) ablk) =
          encodeLE 4 (GlTF.wrap32 a.componentType) := by
        simpa [a] using hm2
      have htyF : List.take 4 (List.drop (accbase.o + i * 416 + 48) ablk) =
          encodeLE 4 (GlTF.wrap32 a.type) := by
        simpa [a] using hm4
      have hafF : List.take 4 (List.drop (accbase.o + i * 416 + 16) ablk) =
          encodeLE 4 (GlTF.wrap32 a.bufferView) := by
        simpa [a] using hm0
      have hboF : List.take 8 (List.drop (accbase.o + i * 416 + 24) ablk) =
          encodeLE 8 a.byteOffset.toNat := by
        simpa [a] using hm1
      have hcntF : List.take 8 (List.drop (accbase.o + i * 416 + 40) ablk) =
          encodeLE 8 a.count.toNat := by
        simpa [a] using hm3
      have hspisF : List.take 4 (List.drop (accbase.o + i * 416 + 92) ablk) =
          encodeLE 4 (GlTF.wrap32 a.sparse.isSparse) := by
        simpa [a] using hm5
      have hspcF : List.take 4 (List.drop (accbase.o + i * 416 + 88) ablk) =
          encodeLE 4 (GlTF.wrap32 a.sparse.count) := by
        simpa [a] using hm6
      have hspictF : List.take 4 (List.drop (accbase.o + i * 416 + 108) ablk) =
          encodeLE 4 (GlTF.wrap32 a.sparse.indices.componentType) := by
        simpa [a] using hm7
      have hspibvF : List.take 4 (List.drop (accbase.o + i * 416 + 104) ablk) =
          encodeLE 4 (GlTF.wrap32 a.sparse.indices.bufferView) := by
        simpa [a] using hm8
      have hspioffF : List.take 8 (List.drop (accbase.o + i * 416 + 96) ablk) =
          encodeLE 8 a.sparse.indices.byteOffset.toNat := by
        simpa [a] using hm9
      have hspvbvF : List.take 4 (List.drop (accbase.o + i * 416 + 184) ablk) =
          encodeLE 4 (GlTF.wrap32 a.sparse.values.bufferView) := by
        simpa [a] using hm10
      have hspvoffF : List.take 8 (List.drop (accbase.o + i * 416 + 192) ablk) =
          encodeLE 8 a.sparse.values.byteOffset.toNat := by
        simpa [a] using hm11
      have hcall : EvE Gen.prog ⟨loc, m, ro⟩
          (.call 48 [(.var 0), (.index (.load .ptr (.field (.var 0) 8)) (.var 1) 416)])
          (.int IntTy.i32 (if Validate.accessorOk mo a then 1 else 0)) :=
        evCallAccessorOk loc m ro (.var 0)
          (.index (.load .ptr (.field (.var 0) 8)) (.var 1) 416)
          mp mq mblk bvbase bvblk accbase.b (accbase.o + i * 416) ablk mo a hm (by omega)
          hvptr hvbase hvcount hvlen32 hbvs haccs.hm
          (by have := haccs.hbnd i hilt; exact this)
          hctF htyF hafF hboF hcntF hspisF hspcF hspictF hspibvF
          hspioffF hspvbvF hspvoffF
          (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 0) hloc0) hidx
      have hlnot : EvE Gen.prog ⟨loc, m, ro⟩
          (.un .lnot IntTy.i32 (.call 48 [
            (.var 0),
            (.index (.load .ptr (.field (.var 0) 8)) (.var 1) 416)]))
          (boolVal (!(Validate.accessorOk mo a))) :=
        evLnotBool loc m ro _ _ (by simpa [boolVal] using hcall)
      by_cases hok : Validate.accessorOk mo a = true
      · have hokF : (!(Validate.accessorOk mo a)) = false := by simp [hok]
        have htr : truthy (boolVal (!(Validate.accessorOk mo a))) = .ok false := by
          simp [truthy_boolVal, hokF]
        have hinner : ExS Gen.prog ⟨loc, m, ro⟩
            (.ite (.un .lnot IntTy.i32 (.call 48 [
              (.var 0),
              (.index (.load .ptr (.field (.var 0) 8)) (.var 1) 416)]))
              (.ret (some (.const (.int IntTy.i32 0)))) .skip)
            .normal ⟨loc, m, ro⟩ :=
          ExS.ite (a := _) (b := .skip) (bc := false) hlnot htr ExS.skip
        have hbody : ExS Gen.prog ⟨loc, m, ro⟩
            (.ite condE
              (.ite (.un .lnot IntTy.i32 (.call 48 [
                (.var 0),
                (.index (.load .ptr (.field (.var 0) 8)) (.var 1) 416)]))
                (.ret (some (.const (.int IntTy.i32 0)))) .skip)
              .brk) .normal ⟨loc, m, ro⟩ :=
          ExS.ite (a := _) (b := .brk) (bc := true) hcond hcondT hinner
        have hstep : ExS Gen.prog ⟨loc, m, ro⟩ rangeLoopStepStmt .normal
            ⟨loc.upd 1 (.int IntTy.u32 (i + 1)), m, ro⟩ :=
          rangeLoopStep_exs loc m ro i hi32 hnext hloc1
        have hloc0' : loc.upd 1 (.int IntTy.u32 (i + 1)) 0 = some (.ptr mp mq) := by
          simpa [Locals.upd] using hloc0
        have hloc1' : loc.upd 1 (.int IntTy.u32 (i + 1)) 1 =
            some (.int IntTy.u32 (i + 1)) := by simp [Locals.upd]
        have hr' : mo.accessors.length - (i + 1) = r := by omega
        have hi' : i + 1 ≤ mo.accessors.length := by omega
        have hi32' : i + 1 < 4294967296 := hnext
        obtain ⟨stT, hloopT, hmemT, hloc0T⟩ :=
          ih (i + 1) (loc.upd 1 (.int IntTy.u32 (i + 1))) hr' hi' hi32' hloc0' hloc1'
        have hdrop : mo.accessors.drop i = a :: mo.accessors.drop (i + 1) := by
          have := List.drop_eq_getElem_cons (l := mo.accessors) (i := i) (h := hilt)
          simp [a]
        have hallEq : (mo.accessors.drop i).all (Validate.accessorOk mo) =
            (Validate.accessorOk mo a &&
              (mo.accessors.drop (i + 1)).all (Validate.accessorOk mo)) := by
          rw [hdrop, List.all_cons]
        have hloop : ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__ranges_ok_loop2
            (if (mo.accessors.drop i).all (Validate.accessorOk mo) then .normal
             else .ret (some (.int IntTy.i32 0))) stT := by
          by_cases htail : (mo.accessors.drop (i + 1)).all (Validate.accessorOk mo) = true
          · have hallT : (mo.accessors.drop i).all (Validate.accessorOk mo) = true := by
              rw [hallEq, hok, htail]; simp
            have hrecOut : ExS Gen.prog ⟨loc.upd 1 (.int IntTy.u32 (i + 1)), m, ro⟩
                Gen.tg3__ranges_ok_loop2 .normal stT := by
              simpa [htail] using hloopT
            rw [if_pos hallT]
            have h := ExS.loop_next (body := _) (step := rangeLoopStepStmt)
              hbody (Or.inl rfl) hstep hrecOut
            exact h
          · have htailF : (mo.accessors.drop (i + 1)).all (Validate.accessorOk mo) = false :=
              Bool.eq_false_iff.mpr htail
            have hallF : (mo.accessors.drop i).all (Validate.accessorOk mo) = false := by
              rw [hallEq, hok, htailF]; simp
            have hrecOut : ExS Gen.prog ⟨loc.upd 1 (.int IntTy.u32 (i + 1)), m, ro⟩
                Gen.tg3__ranges_ok_loop2
                (.ret (some (.int IntTy.i32 0))) stT := by
              simpa [htailF] using hloopT
            rw [if_neg (by simp [hallF])]
            have h := ExS.loop_next (body := _) (step := rangeLoopStepStmt)
              hbody (Or.inl rfl) hstep hrecOut
            exact h
        have hloc0T' : stT.locals 0 = loc 0 := by
          rw [hloc0T]
          simp [Locals.upd, hloc0]
        exact ⟨stT, hloop, hmemT, hloc0T'⟩
      · have hokF : Validate.accessorOk mo a = false := Bool.eq_false_iff.mpr hok
        have htr : truthy (boolVal (!(Validate.accessorOk mo a))) = .ok true := by
          simp [truthy_boolVal, hokF]
        have hinner : ExS Gen.prog ⟨loc, m, ro⟩
            (.ite (.un .lnot IntTy.i32 (.call 48 [
              (.var 0),
              (.index (.load .ptr (.field (.var 0) 8)) (.var 1) 416)]))
              (.ret (some (.const (.int IntTy.i32 0)))) .skip)
            (.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ :=
          ExS.ite (a := _) (b := .skip) (bc := true) hlnot htr
            (ExS.ret (EvE.const (v := .int IntTy.i32 0)))
        have hbody : ExS Gen.prog ⟨loc, m, ro⟩
            (.ite condE
              (.ite (.un .lnot IntTy.i32 (.call 48 [
                (.var 0),
                (.index (.load .ptr (.field (.var 0) 8)) (.var 1) 416)]))
                (.ret (some (.const (.int IntTy.i32 0)))) .skip)
              .brk) (.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ :=
          ExS.ite (a := _) (b := .brk) (bc := true) hcond hcondT hinner
        have hdrop : mo.accessors.drop i = a :: mo.accessors.drop (i + 1) := by
          have := List.drop_eq_getElem_cons (l := mo.accessors) (i := i) (h := hilt)
          simp [a]
        have hallEq : (mo.accessors.drop i).all (Validate.accessorOk mo) =
            (Validate.accessorOk mo a &&
              (mo.accessors.drop (i + 1)).all (Validate.accessorOk mo)) := by
          rw [hdrop, List.all_cons]
        have hallF : (mo.accessors.drop i).all (Validate.accessorOk mo) = false := by
          rw [hallEq, hokF]; simp
        rw [if_neg (by simp [hallF])]
        have h := ExS.loop_ret (body := _) (step := rangeLoopStepStmt)
          (v := some (.int IntTy.i32 0)) hbody
        refine ⟨⟨loc, m, ro⟩, ?_, rfl, ?_⟩
        · exact h
        · rfl
  exact aux (mo.accessors.length - i) i loc rfl hi hi32 h0 h1


theorem ranges_ok_correct
    (loc : Locals) (m : Mem) (ro : Bool)
    (mp mq : Nat) (mblk : Block)
    (bbase : Loc) (bblk : Block) (bvbase : Loc) (bvblk : Block)
    (accbase : Loc) (ablk : Block) (mo : Model)
    (h0 : loc 0 = some (.ptr mp mq)) (hm : m mp = some mblk)
    (hmblk : mq + 68 ≤ mblk.length)
    (hbptr : 0 < mo.buffers.length → List.take 8 (List.drop (mq + 40) mblk) =
      encodeLE 8 (ptrPack (.ptr bbase.b bbase.o)))
    (hbbase : bbase.Ok)
    (hbcount : List.take 4 (List.drop (mq + 48) mblk) =
      encodeLE 4 mo.buffers.length)
    (hblen32 : mo.buffers.length < 4294967296)
    (hbufs : BufArrayAt m bbase bblk mo.buffers)
    (hvptr : 0 < mo.bufferViews.length → List.take 8 (List.drop (mq + 56) mblk) =
      encodeLE 8 (ptrPack (.ptr bvbase.b bvbase.o)))
    (hvbase : bvbase.Ok)
    (hvcount : List.take 4 (List.drop (mq + 64) mblk) =
      encodeLE 4 mo.bufferViews.length)
    (hvlen32 : mo.bufferViews.length < 4294967296)
    (hbvs : BVArrayAt m bvbase bvblk mo.bufferViews)
    (haptr : 0 < mo.accessors.length → List.take 8 (List.drop (mq + 8) mblk) =
      encodeLE 8 (ptrPack (.ptr accbase.b accbase.o)))
    (habase : accbase.Ok)
    (hacount : List.take 4 (List.drop (mq + 16) mblk) =
      encodeLE 4 mo.accessors.length)
    (halen32 : mo.accessors.length < 4294967296)
    (haccs : AccArrayAt m accbase ablk mo.accessors) :
    ∃ st', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__ranges_ok.body
      (.ret (some (.int IntTy.i32 (if Validate.rangesOk mo then 1 else 0)))) st' ∧
      st'.mem = m ∧ st'.locals 0 = loc 0 := by
  let zeroStmt : Stmt :=
    .set 1 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))
  have hsetZ : ∀ (lc : Locals) (rr : Bool),
      ExS Gen.prog ⟨lc, m, rr⟩ zeroStmt .normal
        ⟨lc.upd 1 (.int IntTy.u32 0), m, rr⟩ := by
    intro lc rr
    exact ExS.set (i := 1)
      (EvE.cast (EvE.const (v := .int IntTy.i32 0)) evalCast_u32_i32_zero)
  have hbodyEq : Gen.tg3__ranges_ok.body =
      .seq (.seq zeroStmt Gen.tg3__ranges_ok_loop0)
        (.seq (.seq zeroStmt Gen.tg3__ranges_ok_loop1)
          (.seq (.seq zeroStmt Gen.tg3__ranges_ok_loop2)
            (.ret (some (.const (.int IntTy.i32 1)))))) := by
    dsimp [zeroStmt]
    rfl
  rw [hbodyEq]
  let lZ : Locals := loc.upd 1 (.int IntTy.u32 0)
  have hlZ0 : lZ 0 = some (.ptr mp mq) := by
    show (loc.upd 1 (.int IntTy.u32 0)) 0 = _
    rw [show (loc.upd 1 (.int IntTy.u32 0)) 0 = loc 0 from by simp [Locals.upd]]
    exact h0
  have hlZ1 : lZ 1 = some (.int IntTy.u32 0) := by simp [lZ, Locals.upd]
  have hL0init : ExS Gen.prog ⟨loc, m, ro⟩ zeroStmt .normal ⟨lZ, m, ro⟩ :=
    hsetZ loc ro
  -- Process loop0, branch on all buffers
  by_cases hba : mo.buffers.all Validate.bufferOk = true
  · obtain ⟨st0, hL0o, hst0m, hst00⟩ :=
      ranges_loop0_exs (loc := lZ) (m := m) (ro := ro)
        mp mq mblk bbase bblk mo hlZ0 hm (by omega)
        hbptr hbbase hbcount hblen32 hbufs
        0 (by omega) (by omega) hlZ1
    have hL0n : ExS Gen.prog ⟨lZ, m, ro⟩ Gen.tg3__ranges_ok_loop0 .normal st0 := by
      simpa [hba] using hL0o
    have hA0n : ExS Gen.prog ⟨loc, m, ro⟩
        (.seq zeroStmt Gen.tg3__ranges_ok_loop0) .normal st0 :=
      ExS.seq hL0init hL0n
    rcases st0 with ⟨lc0, mm0, rr0⟩
    dsimp only at hst0m hst00
    subst mm0
    have hlc0_0 : lc0 0 = some (.ptr mp mq) := by
      rw [hst00]
      exact hlZ0
    have hset1 : ExS Gen.prog ⟨lc0, m, rr0⟩ zeroStmt .normal
        ⟨lc0.upd 1 (.int IntTy.u32 0), m, rr0⟩ := hsetZ lc0 rr0
    let lc0Z : Locals := lc0.upd 1 (.int IntTy.u32 0)
    have hlc0Z0 : lc0Z 0 = some (.ptr mp mq) := by
      show (lc0.upd 1 (.int IntTy.u32 0)) 0 = _
      rw [show (lc0.upd 1 (.int IntTy.u32 0)) 0 = lc0 0 from by simp [Locals.upd]]
      exact hlc0_0
    have hlc0Z1 : lc0Z 1 = some (.int IntTy.u32 0) := by simp [lc0Z, Locals.upd]
    by_cases hva : mo.bufferViews.all (Validate.bufferViewOk mo) = true
    · obtain ⟨st1, hL1o, hst1m, hst10⟩ :=
        ranges_loop1_exs (loc := lc0Z) (m := m) (ro := rr0)
          mp mq mblk bbase bblk bvbase bvblk mo hlc0Z0 hm (by omega)
          hbptr hbbase hbcount hblen32 hbufs
          hvptr hvbase hvcount hvlen32 hbvs
          0 (by omega) (by omega) hlc0Z1
      have hL1n : ExS Gen.prog ⟨lc0Z, m, rr0⟩ Gen.tg3__ranges_ok_loop1 .normal st1 := by
        simpa [hva] using hL1o
      have hA1n : ExS Gen.prog ⟨lc0, m, rr0⟩
          (.seq zeroStmt Gen.tg3__ranges_ok_loop1) .normal st1 :=
        ExS.seq hset1 hL1n
      rcases st1 with ⟨lc1, mm1, rr1⟩
      dsimp only at hst1m hst10
      subst mm1
      have hlc1_0 : lc1 0 = some (.ptr mp mq) := by
        rw [hst10]
        exact hlc0Z0
      have hset2 : ExS Gen.prog ⟨lc1, m, rr1⟩ zeroStmt .normal
          ⟨lc1.upd 1 (.int IntTy.u32 0), m, rr1⟩ := hsetZ lc1 rr1
      let lc1Z : Locals := lc1.upd 1 (.int IntTy.u32 0)
      have hlc1Z0 : lc1Z 0 = some (.ptr mp mq) := by
        show (lc1.upd 1 (.int IntTy.u32 0)) 0 = _
        rw [show (lc1.upd 1 (.int IntTy.u32 0)) 0 = lc1 0 from by simp [Locals.upd]]
        exact hlc1_0
      have hlc1Z1 : lc1Z 1 = some (.int IntTy.u32 0) := by simp [lc1Z, Locals.upd]
      by_cases haa : mo.accessors.all (Validate.accessorOk mo) = true
      · obtain ⟨st2, hL2o, hst2m, hst20⟩ :=
          ranges_loop2_exs (loc := lc1Z) (m := m) (ro := rr1)
            mp mq mblk bvbase bvblk accbase ablk mo hlc1Z0 hm (by omega)
            hvptr hvbase hvcount hvlen32 hbvs
            haptr habase hacount halen32 haccs
            0 (by omega) (by omega) hlc1Z1
        have hL2n : ExS Gen.prog ⟨lc1Z, m, rr1⟩ Gen.tg3__ranges_ok_loop2 .normal st2 := by
          simpa [haa] using hL2o
        have hA2n : ExS Gen.prog ⟨lc1, m, rr1⟩
            (.seq zeroStmt Gen.tg3__ranges_ok_loop2) .normal st2 :=
          ExS.seq hset2 hL2n
        rcases st2 with ⟨lc2, mm2, rr2⟩
        dsimp only at hst2m hst20
        subst mm2
        have hret1 : ExS Gen.prog ⟨lc2, m, rr2⟩
            (.ret (some (.const (.int IntTy.i32 1))))
            (.ret (some (.int IntTy.i32 1))) ⟨lc2, m, rr2⟩ :=
          ExS.ret (EvE.const (v := .int IntTy.i32 1))
        have hR2 : ExS Gen.prog ⟨lc1, m, rr1⟩
            (.seq (.seq zeroStmt Gen.tg3__ranges_ok_loop2)
              (.ret (some (.const (.int IntTy.i32 1)))))
            (.ret (some (.int IntTy.i32 1))) ⟨lc2, m, rr2⟩ :=
          ExS.seq hA2n hret1
        have hR1 : ExS Gen.prog ⟨lc0, m, rr0⟩
            (.seq (.seq zeroStmt Gen.tg3__ranges_ok_loop1)
              (.seq (.seq zeroStmt Gen.tg3__ranges_ok_loop2)
                (.ret (some (.const (.int IntTy.i32 1))))))
            (.ret (some (.int IntTy.i32 1))) ⟨lc2, m, rr2⟩ :=
          ExS.seq hA1n hR2
        have hwhole : ExS Gen.prog ⟨loc, m, ro⟩
            (.seq (.seq zeroStmt Gen.tg3__ranges_ok_loop0)
              (.seq (.seq zeroStmt Gen.tg3__ranges_ok_loop1)
                (.seq (.seq zeroStmt Gen.tg3__ranges_ok_loop2)
                  (.ret (some (.const (.int IntTy.i32 1)))))))
            (.ret (some (.int IntTy.i32 1))) ⟨lc2, m, rr2⟩ :=
          ExS.seq hA0n hR1
        have hrk : Validate.rangesOk mo = true := by
          simp [Validate.rangesOk, hba, hva, haa]
        have hval : (if Validate.rangesOk mo then (1 : Nat) else 0) = 1 := by
          simp [hrk]
        refine ⟨⟨lc2, m, rr2⟩, ?_, rfl, ?_⟩
        · simpa [hval] using hwhole
        · change lc2 0 = loc 0
          exact hst20.trans (hlc1Z0.trans h0.symm)
      · have haaF : mo.accessors.all (Validate.accessorOk mo) = false :=
          Bool.eq_false_iff.mpr haa
        obtain ⟨st2, hL2o, hst2m, hst20⟩ :=
          ranges_loop2_exs (loc := lc1Z) (m := m) (ro := rr1)
            mp mq mblk bvbase bvblk accbase ablk mo hlc1Z0 hm (by omega)
            hvptr hvbase hvcount hvlen32 hbvs
            haptr habase hacount halen32 haccs
            0 (by omega) (by omega) hlc1Z1
        have hL2r : ExS Gen.prog ⟨lc1Z, m, rr1⟩ Gen.tg3__ranges_ok_loop2
            (.ret (some (.int IntTy.i32 0))) st2 := by
          simpa [haaF] using hL2o
        have hA2r : ExS Gen.prog ⟨lc1, m, rr1⟩
            (.seq zeroStmt Gen.tg3__ranges_ok_loop2)
            (.ret (some (.int IntTy.i32 0))) st2 :=
          ExS.seq hset2 hL2r
        have hR2 : ExS Gen.prog ⟨lc1, m, rr1⟩
            (.seq (.seq zeroStmt Gen.tg3__ranges_ok_loop2)
              (.ret (some (.const (.int IntTy.i32 1)))))
            (.ret (some (.int IntTy.i32 0))) st2 :=
          ExS.seq_ret hA2r
        have hR1 : ExS Gen.prog ⟨lc0, m, rr0⟩
            (.seq (.seq zeroStmt Gen.tg3__ranges_ok_loop1)
              (.seq (.seq zeroStmt Gen.tg3__ranges_ok_loop2)
                (.ret (some (.const (.int IntTy.i32 1))))))
            (.ret (some (.int IntTy.i32 0))) st2 :=
          ExS.seq hA1n hR2
        have hwhole : ExS Gen.prog ⟨loc, m, ro⟩
            (.seq (.seq zeroStmt Gen.tg3__ranges_ok_loop0)
              (.seq (.seq zeroStmt Gen.tg3__ranges_ok_loop1)
                (.seq (.seq zeroStmt Gen.tg3__ranges_ok_loop2)
                  (.ret (some (.const (.int IntTy.i32 1)))))))
            (.ret (some (.int IntTy.i32 0))) st2 :=
          ExS.seq hA0n hR1
        have hrkF : Validate.rangesOk mo = false := by
          simp [Validate.rangesOk, hba, hva, haaF]
        have hval : (if Validate.rangesOk mo then (1 : Nat) else 0) = 0 := by
          simp [hrkF]
        refine ⟨st2, ?_, hst2m, ?_⟩
        · simpa [hval] using hwhole
        · exact hst20.trans (hlc1Z0.trans h0.symm)
    · have hvaF : mo.bufferViews.all (Validate.bufferViewOk mo) = false :=
        Bool.eq_false_iff.mpr hva
      obtain ⟨st1, hL1o, hst1m, hst10⟩ :=
        ranges_loop1_exs (loc := lc0Z) (m := m) (ro := rr0)
          mp mq mblk bbase bblk bvbase bvblk mo hlc0Z0 hm (by omega)
          hbptr hbbase hbcount hblen32 hbufs
          hvptr hvbase hvcount hvlen32 hbvs
          0 (by omega) (by omega) hlc0Z1
      have hL1r : ExS Gen.prog ⟨lc0Z, m, rr0⟩ Gen.tg3__ranges_ok_loop1
          (.ret (some (.int IntTy.i32 0))) st1 := by
        simpa [hvaF] using hL1o
      have hA1r : ExS Gen.prog ⟨lc0, m, rr0⟩
          (.seq zeroStmt Gen.tg3__ranges_ok_loop1)
          (.ret (some (.int IntTy.i32 0))) st1 :=
        ExS.seq hset1 hL1r
      have hR1r : ExS Gen.prog ⟨lc0, m, rr0⟩
          (.seq (.seq zeroStmt Gen.tg3__ranges_ok_loop1)
            (.seq (.seq zeroStmt Gen.tg3__ranges_ok_loop2)
              (.ret (some (.const (.int IntTy.i32 1))))))
          (.ret (some (.int IntTy.i32 0))) st1 :=
        ExS.seq_ret hA1r
      have hwhole : ExS Gen.prog ⟨loc, m, ro⟩
          (.seq (.seq zeroStmt Gen.tg3__ranges_ok_loop0)
            (.seq (.seq zeroStmt Gen.tg3__ranges_ok_loop1)
              (.seq (.seq zeroStmt Gen.tg3__ranges_ok_loop2)
                (.ret (some (.const (.int IntTy.i32 1)))))))
          (.ret (some (.int IntTy.i32 0))) st1 :=
        ExS.seq hA0n hR1r
      have hrkF : Validate.rangesOk mo = false := by
        simp [Validate.rangesOk, hba, hvaF]
      have hval : (if Validate.rangesOk mo then (1 : Nat) else 0) = 0 := by
        simp [hrkF]
      refine ⟨st1, ?_, hst1m, ?_⟩
      · simpa [hval] using hwhole
      · exact hst10.trans (hlc0Z0.trans h0.symm)
  · have hbaF : mo.buffers.all Validate.bufferOk = false :=
      Bool.eq_false_iff.mpr hba
    obtain ⟨st0, hL0o, hst0m, hst00⟩ :=
      ranges_loop0_exs (loc := lZ) (m := m) (ro := ro)
        mp mq mblk bbase bblk mo hlZ0 hm (by omega)
        hbptr hbbase hbcount hblen32 hbufs
        0 (by omega) (by omega) hlZ1
    have hL0r : ExS Gen.prog ⟨lZ, m, ro⟩ Gen.tg3__ranges_ok_loop0
        (.ret (some (.int IntTy.i32 0))) st0 := by
      simpa [hbaF] using hL0o
    have hA0r : ExS Gen.prog ⟨loc, m, ro⟩
        (.seq zeroStmt Gen.tg3__ranges_ok_loop0)
        (.ret (some (.int IntTy.i32 0))) st0 :=
      ExS.seq hL0init hL0r
    have hwhole : ExS Gen.prog ⟨loc, m, ro⟩
        (.seq (.seq zeroStmt Gen.tg3__ranges_ok_loop0)
          (.seq (.seq zeroStmt Gen.tg3__ranges_ok_loop1)
            (.seq (.seq zeroStmt Gen.tg3__ranges_ok_loop2)
              (.ret (some (.const (.int IntTy.i32 1)))))))
        (.ret (some (.int IntTy.i32 0))) st0 :=
      ExS.seq_ret hA0r
    have hrkF : Validate.rangesOk mo = false := by
      simp [Validate.rangesOk, hbaF]
    have hval : (if Validate.rangesOk mo then (1 : Nat) else 0) = 0 := by
      simp [hrkF]
    refine ⟨st0, ?_, hst0m, ?_⟩
    · simpa [hval] using hwhole
    · exact hst00.trans (hlZ0.trans h0.symm)

end GlTF.C.Proofs
