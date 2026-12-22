import GlTF.C.Proofs.T2Masks
import GlTF.C.Proofs.T2Spec
namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Glb
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem evalBin_ge_u32 (a c : Nat) (ha : a < 4294967296) (hc : c < 4294967296) :
    evalBin .ge (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 c)
      = .ok (boolVal (a ≥ c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem evalCast_u64_i32_5 :
    evalCast IntTy.u64 (.int IntTy.i32 5) = .ok (.int IntTy.u64 5) := by
  simp [evalCast, IntTy.u64, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]

def dataUriExpr : Expr :=
  .cond (.land (.land (.var 0)
      (.bin .ge (some IntTy.u32) (.var 1) (.const (.int IntTy.u32 5))))
    (.bin .eq (some IntTy.i32)
      (.memcmp (.var 0) (.const (.ptr 4096 0))
        (.cast IntTy.u64 (.const (.int IntTy.i32 5))))
      (.const (.int IntTy.i32 0))))
    (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0))

theorem data_uri_body_eq : Gen.tg3_is_data_uri.body = .ret (some dataUriExpr) := rfl

theorem data_prefix_take5 : List.take 5 Gen.literals = [0x64, 0x61, 0x74, 0x61, 0x3a] := by decide
theorem data_prefix_len : 5 ≤ Gen.literals.length := by decide

theorem data_uri_expr_ev
    (loc : Locals) (m : Mem) (ro : Bool) (b o len : Nat) (blk : Block)
    (h0 : loc 0 = some (.ptr b o))
    (h1 : loc 1 = some (.int IntTy.u32 len))
    (hm : m b = some blk)
    (hlit : m 4096 = some Gen.literals)
    (hlen32 : len < 4294967296)
    (hbound : 5 ≤ len → o + 5 ≤ blk.length) :
    EvE Gen.prog ⟨loc, m, ro⟩ dataUriExpr
      (.int IntTy.i32 (GlTF.B64.isDataUri (List.take len (List.drop o blk)))) := by
  let pref : List UInt8 := [0x64, 0x61, 0x74, 0x61, 0x3a]
  have hvar0 : EvE Gen.prog ⟨loc, m, ro⟩ (.var 0) (.ptr b o) := EvE.var h0
  have hge : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .ge (some IntTy.u32) (.var 1) (.const (.int IntTy.u32 5)))
      (boolVal (decide (len ≥ 5))) := by
    refine EvE.bin (EvE.var h1) (EvE.const _) ?_
    simpa using evalBin_ge_u32 len 5 hlen32 (by decide)
  have hlit5 : List.take 5 Gen.literals = pref := by
    simpa [pref] using data_prefix_take5
  have hlitlen : 5 ≤ Gen.literals.length := data_prefix_len
  by_cases hlen : 5 ≤ len
  · have hgeTrue : decide (len ≥ 5) = true := decide_eq_true_eq.mpr hlen
    have hgeExp : truthy (boolVal (decide (len ≥ 5))) = .ok true := by
      rw [truthy_boolVal]; exact congrArg Res.ok hgeTrue
    have hinner : EvE Gen.prog ⟨loc, m, ro⟩
        (.land (.var 0)
          (.bin .ge (some IntTy.u32) (.var 1) (.const (.int IntTy.u32 5))))
        (boolVal true) :=
      EvE.land_true hvar0 (by rfl) hge hgeExp
    -- evaluate the memcmp subexpression
    have hna : o + 5 ≤ blk.length := hbound hlen
    obtain ⟨v, hmc, hv32⟩ :=
      memcmpAt_result_lt (m := m) (ba := b) (bb := 4096) (oa := o) (ob := 0) (n := 5)
        hm hlit hna (by simpa using hlitlen)
    have hcast5 : EvE Gen.prog ⟨loc, m, ro⟩
        (.cast IntTy.u64 (.const (.int IntTy.i32 5))) (.int IntTy.u64 5) :=
      EvE.cast (EvE.const _) evalCast_u64_i32_5
    have hcmp : EvE Gen.prog ⟨loc, m, ro⟩
        (.memcmp (.var 0) (.const (.ptr 4096 0))
          (.cast IntTy.u64 (.const (.int IntTy.i32 5)))) (.int IntTy.i32 v) :=
      EvE.memcmp hvar0 (EvE.const _) hcast5 hmc
    have hcmpEq : EvE Gen.prog ⟨loc, m, ro⟩
        (.bin .eq (some IntTy.i32)
          (.memcmp (.var 0) (.const (.ptr 4096 0))
            (.cast IntTy.u64 (.const (.int IntTy.i32 5))))
          (.const (.int IntTy.i32 0))) (boolVal (decide (v = 0))) := by
      refine EvE.bin hcmp (EvE.const _) ?_
      simpa using evalBin_eq_i32_zero v hv32
    have hveq : (v = 0) ↔ List.take 5 (List.drop o blk) = pref := by
      have hmzero := memcmpAt_zero_iff hm hlit hna (by simpa using hlitlen) hmc
      rw [hmzero]
      simp only [List.drop_zero, hlit5, pref]
    have htake5_d : (List.take len (List.drop o blk)).take 5 = List.take 5 (List.drop o blk) := by
      rw [List.take_take]
      congr 1
      omega
    have hlen_d : 5 ≤ (List.take len (List.drop o blk)).length := by
      rw [List.length_take]
      rw [List.length_drop]
      omega
    have hIs : GlTF.B64.isDataUri (List.take len (List.drop o blk)) =
        if decide (v = 0) then 1 else 0 := by
      unfold GlTF.B64.isDataUri
      have hcond : (5 ≤ (List.take len (List.drop o blk)).length ∧
          (List.take len (List.drop o blk)).take 5 = [0x64, 0x61, 0x74, 0x61, 0x3a])
          ↔ (v = 0) := by
        rw [htake5_d]
        constructor
        · intro h; exact hveq.mpr h.2
        · intro h; exact ⟨hlen_d, hveq.mp h⟩
      by_cases hv0 : v = 0
      · have hc : 5 ≤ (List.take len (List.drop o blk)).length ∧
            (List.take len (List.drop o blk)).take 5 = [0x64, 0x61, 0x74, 0x61, 0x3a] :=
          hcond.mpr hv0
        rw [if_pos hc, if_pos (decide_eq_true_eq.mpr hv0)]
      · have hc : ¬ (5 ≤ (List.take len (List.drop o blk)).length ∧
            (List.take len (List.drop o blk)).take 5 = [0x64, 0x61, 0x74, 0x61, 0x3a]) :=
          fun h => hv0 (hcond.mp h)
        rw [if_neg hc, if_neg (by
          intro hb; exact hv0 (decide_eq_true_eq.mp hb))]
    by_cases hv0 : v = 0
    · have ht : truthy (boolVal (decide (v = 0))) = .ok true := by
        rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_true_eq.mpr hv0)
      have houter : EvE Gen.prog ⟨loc, m, ro⟩
          (.land (.land (.var 0)
            (.bin .ge (some IntTy.u32) (.var 1) (.const (.int IntTy.u32 5))))
            (.bin .eq (some IntTy.i32)
              (.memcmp (.var 0) (.const (.ptr 4096 0))
                (.cast IntTy.u64 (.const (.int IntTy.i32 5))))
              (.const (.int IntTy.i32 0))))
          (boolVal true) :=
        EvE.land_true hinner (truthy_boolVal true) hcmpEq ht
      have hcond : EvE Gen.prog ⟨loc, m, ro⟩ dataUriExpr (.int IntTy.i32 1) :=
        EvE.cond (bc := true) houter (truthy_boolVal true) (EvE.const _)
      have his1 : GlTF.B64.isDataUri (List.take len (List.drop o blk)) = 1 := by
        rw [hIs]; simp [hv0]
      rw [his1]; exact hcond
    · have hf : truthy (boolVal (decide (v = 0))) = .ok false := by
        rw [truthy_boolVal]
        exact congrArg Res.ok (decide_eq_false_iff_not.mpr hv0)
      have houter : EvE Gen.prog ⟨loc, m, ro⟩
          (.land (.land (.var 0)
            (.bin .ge (some IntTy.u32) (.var 1) (.const (.int IntTy.u32 5))))
            (.bin .eq (some IntTy.i32)
              (.memcmp (.var 0) (.const (.ptr 4096 0))
                (.cast IntTy.u64 (.const (.int IntTy.i32 5))))
              (.const (.int IntTy.i32 0))))
          (boolVal false) :=
        EvE.land_true hinner (truthy_boolVal true) hcmpEq hf
      have hcond : EvE Gen.prog ⟨loc, m, ro⟩ dataUriExpr (.int IntTy.i32 0) :=
        EvE.cond (bc := false) houter (truthy_boolVal false) (EvE.const _)
      have his0 : GlTF.B64.isDataUri (List.take len (List.drop o blk)) = 0 := by
        rw [hIs]; simp [hv0]
      rw [his0]; exact hcond
  · have hgeFalse : decide (len ≥ 5) = false :=
      decide_eq_false_iff_not.mpr hlen
    have hgeExp : truthy (boolVal (decide (len ≥ 5))) = .ok false := by
      rw [truthy_boolVal]; exact congrArg Res.ok hgeFalse
    have hinner : EvE Gen.prog ⟨loc, m, ro⟩
        (.land (.var 0)
          (.bin .ge (some IntTy.u32) (.var 1) (.const (.int IntTy.u32 5))))
        (boolVal false) :=
      EvE.land_true hvar0 (by rfl) hge hgeExp
    have houter : EvE Gen.prog ⟨loc, m, ro⟩
        (.land (.land (.var 0)
          (.bin .ge (some IntTy.u32) (.var 1) (.const (.int IntTy.u32 5))))
          (.bin .eq (some IntTy.i32)
            (.memcmp (.var 0) (.const (.ptr 4096 0))
              (.cast IntTy.u64 (.const (.int IntTy.i32 5))))
            (.const (.int IntTy.i32 0))))
        (boolVal false) :=
      EvE.land_false hinner (truthy_boolVal false)
    have hcond : EvE Gen.prog ⟨loc, m, ro⟩ dataUriExpr (.int IntTy.i32 0) :=
      EvE.cond (bc := false) houter (truthy_boolVal false) (EvE.const _)
    have his0 : GlTF.B64.isDataUri (List.take len (List.drop o blk)) = 0 := by
      unfold GlTF.B64.isDataUri
      rw [if_neg]
      · intro hc
        have hle := List.length_take_le len (List.drop o blk)
        omega
    rw [his0]; exact hcond

theorem is_data_uri_ptr_correct
    (loc : Locals) (m : Mem) (ro : Bool) (b o len : Nat) (blk : Block)
    (h0 : loc 0 = some (.ptr b o))
    (h1 : loc 1 = some (.int IntTy.u32 len))
    (hm : m b = some blk)
    (hlit : m 4096 = some Gen.literals)
    (hlen32 : len < 4294967296)
    (hbound : 5 ≤ len → o + 5 ≤ blk.length) :
    ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3_is_data_uri.body
      (.ret (some (.int IntTy.i32
        (GlTF.B64.isDataUri (List.take len (List.drop o blk))))))
      ⟨loc, m, ro⟩ := by
  rw [data_uri_body_eq]
  exact ExS.ret (data_uri_expr_ev loc m ro b o len blk h0 h1 hm hlit hlen32 hbound)

theorem is_data_uri_null_correct
    (loc : Locals) (m : Mem) (ro : Bool) (len : Nat)
    (h0 : loc 0 = some .null)
    (h1 : loc 1 = some (.int IntTy.u32 len)) :
    ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3_is_data_uri.body
      (.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ := by
  rw [data_uri_body_eq]
  have hvar0 : EvE Gen.prog ⟨loc, m, ro⟩ (.var 0) .null := EvE.var h0
  have hinner : EvE Gen.prog ⟨loc, m, ro⟩
      (.land (.var 0)
        (.bin .ge (some IntTy.u32) (.var 1) (.const (.int IntTy.u32 5))))
      (boolVal false) :=
    EvE.land_false hvar0 (by rfl)
  have houter : EvE Gen.prog ⟨loc, m, ro⟩
      (.land (.land (.var 0)
        (.bin .ge (some IntTy.u32) (.var 1) (.const (.int IntTy.u32 5))))
        (.bin .eq (some IntTy.i32)
          (.memcmp (.var 0) (.const (.ptr 4096 0))
            (.cast IntTy.u64 (.const (.int IntTy.i32 5))))
          (.const (.int IntTy.i32 0))))
      (boolVal false) :=
    EvE.land_false hinner (truthy_boolVal false)
  have hcond : EvE Gen.prog ⟨loc, m, ro⟩ dataUriExpr (.int IntTy.i32 0) :=
    EvE.cond (bc := false) houter (truthy_boolVal false) (EvE.const _)
  exact ExS.ret hcond

/- Data-URI parsing refinement (`tg3__parse_data_uri`) -/

theorem cons_getElem?_succ (b : UInt8) (bs : List UInt8) (n : Nat) :
    (b :: bs)[n + 1]? = bs[n]? := by simp

theorem firstSemiFrom_shift (k : Nat) (xs : List UInt8) :
    GlTF.B64.firstSemiFrom k xs =
      (GlTF.B64.firstSemiFrom 0 xs).map (fun r => r + k) := by
  induction xs generalizing k with
  | nil => rw [GlTF.B64.firstSemiFrom.eq_1]; rfl
  | cons b bs ih =>
    rw [GlTF.B64.firstSemiFrom.eq_2]
    by_cases h : b = 0x3b
    · rw [if_pos h, GlTF.B64.firstSemiFrom.eq_2]
      simp [h]
    · rw [if_neg h, ih (k + 1)]
      rw [GlTF.B64.firstSemiFrom.eq_2]
      simp only [h, if_false, Nat.zero_add]
      rw [ih 1]
      simp only [Option.map_map]
      congr 1
      funext r
      show r + (k + 1) = (r + 1) + k
      omega

theorem firstSemiFrom_none_of (k : Nat) (xs : List UInt8)
    (h : ∀ j, k ≤ j → j < k + xs.length → xs[j - k]? ≠ some 0x3b) :
    GlTF.B64.firstSemiFrom k xs = none := by
  induction xs generalizing k with
  | nil => rw [GlTF.B64.firstSemiFrom.eq_1]
  | cons b bs ih =>
    have hb : b ≠ 0x3b := by
      have := h k (by omega) (by simp)
      simpa using this
    rw [GlTF.B64.firstSemiFrom.eq_2, if_neg hb]
    apply ih (k + 1)
    intro j hj1 hj2
    have hj := h j (by omega) (by simp; omega)
    have hidx : j - k = (j - (k + 1)) + 1 := by omega
    rw [hidx, cons_getElem?_succ] at hj
    exact hj

theorem firstSemiFrom_some_of (k : Nat) (xs : List UInt8) (r : Nat)
    (hk : k ≤ r) (hr : r < k + xs.length)
    (hx : xs[r - k]? = some 0x3b)
    (hn : ∀ j, k ≤ j → j < r → xs[j - k]? ≠ some 0x3b) :
    GlTF.B64.firstSemiFrom k xs = some r := by
  induction xs generalizing k r with
  | nil => simp at hr; omega
  | cons b bs ih =>
    rw [GlTF.B64.firstSemiFrom.eq_2]
    by_cases hbr : r = k
    · have hb : b = 0x3b := by
        have := hx
        have hsub : r - k = 0 := by omega
        rw [hsub] at this
        simpa using this
      rw [if_pos hb, hbr]
    · have hrk : k < r := by omega
      have hb : b ≠ 0x3b := by
        intro hb; apply hn k (by omega) hrk
        simp [hb]
      rw [if_neg hb]
      have hr' : r < (k + 1) + List.length bs := by
        rw [List.length_cons] at hr
        omega
      apply ih (k + 1) r (by omega) hr'
      · have hidx : r - k = (r - (k + 1)) + 1 := by omega
        rw [hidx, cons_getElem?_succ] at hx
        exact hx
      · intro j hj1 hj2
        have hne := hn j (by omega) hj2
        have hidx : j - k = (j - (k + 1)) + 1 := by omega
        rw [hidx, cons_getElem?_succ] at hne
        exact hne

theorem evalBin_ge_u64 (a c : Nat) (ha : a < 18446744073709551616)
    (hc : c < 18446744073709551616) :
    evalBin .ge (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 c)
      = .ok (boolVal (a ≥ c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem int32_wrap_i8_value (b : Nat) (hb : b < 256) :
    IntTy.wrap IntTy.i32 (IntTy.toInt IntTy.i8 b) =
      if b < 128 then b else 4294967040 + b := by
  have hti : IntTy.toInt IntTy.i8 b = if 128 ≤ b then (b : Int) - 256 else (b : Int) := by
    simp only [IntTy.toInt, IntTy.i8, IntTy.modulus]
    rw [show (2 ^ (8 - 1) : Nat) = 128 by decide]
    by_cases h : 128 ≤ b
    · have h1 : True ∧ b ≥ 128 := ⟨trivial, h⟩
      simp [h, h1]
    · have h1 : ¬ (True ∧ b ≥ 128) := by omega
      simp [h, h1]
  rw [hti]
  by_cases h128 : b < 128
  · have hnot : ¬ 128 ≤ b := by omega
    have hti2 : (if 128 ≤ b then (b : Int) - 256 else (b : Int)) = (b : Int) := by
      rw [if_neg hnot]
    rw [hti2, if_pos h128]
    simp only [IntTy.wrap, IntTy.i32, IntTy.modulus]
    rw [show (2 ^ 32 : Nat) = 4294967296 by decide]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    simp
  · have hge : 128 ≤ b := by omega
    rw [if_pos hge, if_neg h128]
    simp only [IntTy.wrap, IntTy.i32, IntTy.modulus]
    rw [show (2 ^ 32 : Nat) = 4294967296 by decide]
    have heq : ((b : Int) - 256) + (1 : Int) * 4294967296 = (b : Int) + 4294967040 := by omega
    have hmod : ((b : Int) - 256) % 4294967296 = (b : Int) + 4294967040 := by
      rw [← Int.add_mul_emod_self_right ((b : Int) - 256) 1 4294967296]
      rw [heq]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    change (((b : Int) - 256) % (4294967296 : Int)).toNat = 4294967040 + b
    rw [hmod]
    have hnn : ((b : Int) + 4294967040).toNat = 4294967040 + b := by
      have h0 : 0 ≤ (b : Int) + 4294967040 := by omega
      have h1 : ((b : Int) + 4294967040) = ((4294967040 + b : Nat) : Int) := by omega
      rw [h1, Int.toNat_natCast]
    exact hnn

theorem evalCast_i32_i8 (b : Nat) (hb : b < 256) :
    evalCast IntTy.i32 (.int IntTy.i8 b) =
      .ok (.int IntTy.i32 (IntTy.wrap IntTy.i32 (IntTy.toInt IntTy.i8 b))) := by
  simp [evalCast, IntTy.i8]

theorem evalCast_i8_i32_zero :
    evalCast IntTy.i8 (.int IntTy.i32 0) = .ok (.int IntTy.i8 0) := by
  simp [evalCast, IntTy.i8, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]

theorem store_i8_byte (m : Mem) (b o : Nat) (blk : Block) (hm : m b = some blk)
    (v : Nat) (ho : o < blk.length) (hv : v < 256) :
    C.store m (.int IntTy.i8) (.ptr b o) (.int IntTy.i8 v)
      = .ok (m.upd b (splice blk o [v.toUInt8])) := by
  have hb : IntTy.i8.bytes = 1 := rfl
  rw [store_int m b o blk hm .i8 v (by rw [hb]; omega), hb]
  simp only [encodeLE, Nat.mod_eq_of_lt hv]

theorem store_ptr_val (m : Mem) (b o : Nat) (blk : Block) (hm : m b = some blk)
    (ub q : Nat) (ho : o + 8 ≤ blk.length) :
    C.store m .ptr (.ptr b o) (.ptr ub q)
      = .ok (m.upd b (splice blk o (encodeLE 8 (ptrPack (.ptr ub q))))) := by
  unfold C.store
  dsimp
  rw [writeBytes_eq m b o blk hm (encodeLE 8 (ptrPack (.ptr ub q))) (by
    rw [encodeLE_length]; exact ho)]

theorem evIncU64Var (loc : Locals) (m : Mem) (ro : Bool) (id v : Nat)
    (hv : v < 18446744073709551615)
    (hloc : loc id = some (.int IntTy.u64 v)) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var id))
        (.const (.int IntTy.u64 1)))) (.int IntTy.u64 (v + 1)) := by
  have hvc : EvE Gen.prog ⟨loc, m, ro⟩ (.cast IntTy.u64 (.var id))
      (.int IntTy.u64 v) :=
    EvE.cast (EvE.var hloc) (evalCast_u64_u64_lt v (by omega))
  have hone : EvE Gen.prog ⟨loc, m, ro⟩ (.const (.int IntTy.u64 1))
      (.int IntTy.u64 1) := EvE.const _
  have hadd0 := evalBin_add_u64_t3 v 1 (by omega) (by decide)
  have hmod : (v + 1) % 18446744073709551616 = v + 1 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hmod] at hadd0
  have hadd : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var id))
        (.const (.int IntTy.u64 1))) (.int IntTy.u64 (v + 1)) :=
    EvE.bin hvc hone hadd0
  exact EvE.cast hadd (evalCast_u64_u64_lt (v + 1) (by omega))

theorem evIndexCharPtr (loc : Locals) (m : Mem) (ro : Bool) (ub uo i : Nat)
    (idxE : Expr) (blk : Block)
    (h0 : loc 0 = some (.ptr ub uo))
    (hi : EvE Gen.prog ⟨loc, m, ro⟩ idxE (.int IntTy.u64 i))
    (hm : m ub = some blk) (hlen : uo + i ≤ blk.length) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.index (.var 0) idxE 1) (.ptr ub (uo + i)) := by
  refine EvE.index (EvE.var h0) hi ?_
  simp [IntTy.u64, ptrAddN, hm, Nat.mul_one, hlen]

theorem evSemiNe59 (loc : Locals) (m : Mem) (ro : Bool) (ub uo semi : Nat)
    (blk : Block) (b : UInt8)
    (h0 : loc 0 = some (.ptr ub uo))
    (h5 : loc 5 = some (.int IntTy.u64 semi))
    (hm : m ub = some blk) (ho : uo + semi < blk.length)
    (hb : blk[uo + semi]? = some b) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .ne (some IntTy.i32)
        (.cast IntTy.i32 (.load (Ty.int IntTy.i8) (.index (.var 0) (.var 5) 1)))
        (.const (.int IntTy.i32 59)))
      (boolVal (decide (b.toNat ≠ 59))) := by
  have hptr : EvE Gen.prog ⟨loc, m, ro⟩
      (.index (.var 0) (.var 5) 1) (.ptr ub (uo + semi)) :=
    evIndexCharPtr loc m ro ub uo semi (.var 5) blk h0 (EvE.var h5) hm (by omega)
  have hld : EvE Gen.prog ⟨loc, m, ro⟩
      (.load (Ty.int IntTy.i8) (.index (.var 0) (.var 5) 1))
      (.int IntTy.i8 b.toNat) :=
    EvE.load hptr (load_i8_byte m ub blk (uo + semi) b hm (by omega) hb)
  have hcast : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.i32 (.load (Ty.int IntTy.i8) (.index (.var 0) (.var 5) 1)))
      (.int IntTy.i32 (IntTy.wrap IntTy.i32 (IntTy.toInt IntTy.i8 b.toNat))) :=
    EvE.cast hld (evalCast_i32_i8 b.toNat (UInt8.toNat_lt b))
  let rep := IntTy.wrap IntTy.i32 (IntTy.toInt IntTy.i8 b.toNat)
  have hlt : rep < 4294967296 := by
    have := wrap_lt IntTy.i32 (IntTy.toInt IntTy.i8 b.toNat)
    simpa [IntTy.modulus, IntTy.i32, rep] using this
  have hne := evalBin_ne_i32 rep 59 hlt (by decide)
  have hrep : rep = 59 ↔ b.toNat = 59 := by
    have hw := int32_wrap_i8_value b.toNat (UInt8.toNat_lt b)
    simp only [rep, hw]
    by_cases hb128 : b.toNat < 128
    · rw [if_pos hb128]
    · rw [if_neg hb128]
      constructor <;> intro h <;> omega
  have hdec : decide (rep ≠ 59) = decide (b.toNat ≠ 59) := by
    by_cases h : b.toNat = 59
    · have h' : rep = 59 := hrep.mpr h
      simp [h, h']
    · have h' : rep ≠ 59 := fun hr => h (hrep.mp hr)
      simp [h, h']
  refine EvE.bin hcast (EvE.const _) ?_
  rw [hne]
  simp only [hdec]

def parseSemiCond : Expr :=
  .land (.bin .lt (some IntTy.u64) (.var 5) (.var 4))
    (.bin .ne (some IntTy.i32)
      (.cast IntTy.i32 (.load (Ty.int IntTy.i8) (.index (.var 0) (.var 5) 1)))
      (.const (.int IntTy.i32 59)))

def parseSemiIncr : Expr :=
  .cast IntTy.u64 (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var 5))
    (.const (.int IntTy.u64 1)))

theorem parseSemiLoop_eq : Gen.tg3__parse_data_uri_loop0 =
    .loop (.ite parseSemiCond (.set 5 parseSemiIncr) .brk) .skip := rfl

theorem parseSemiLoop_exs
    (loc : Locals) (m : Mem) (ro : Bool) (ub uo len semi : Nat)
    (blk d : Block)
    (h0 : loc 0 = some (.ptr ub uo))
    (h4 : loc 4 = some (.int IntTy.u64 len))
    (h5 : loc 5 = some (.int IntTy.u64 semi))
    (hm : m ub = some blk)
    (hd : List.take len (List.drop uo blk) = d)
    (hdlen : d.length = len)
    (hbound : uo + len ≤ blk.length)
    (hlen64 : len < 18446744073709551616)
    (hle : semi ≤ len) :
    ∃ semi', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__parse_data_uri_loop0 .normal
        ⟨loc.upd 5 (.int IntTy.u64 semi'), m, ro⟩ ∧
      semi' = (match GlTF.B64.firstSemiFrom 0 (d.drop semi) with
              | some rel => semi + rel
              | none => len) := by
  have main : ∀ r (semi : Nat) (loc : Locals),
      len - semi = r → semi ≤ len →
      loc 0 = some (.ptr ub uo) →
      loc 4 = some (.int IntTy.u64 len) →
      loc 5 = some (.int IntTy.u64 semi) →
      ∃ semi', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__parse_data_uri_loop0 .normal
          ⟨loc.upd 5 (.int IntTy.u64 semi'), m, ro⟩ ∧
        semi' = (match GlTF.B64.firstSemiFrom 0 (d.drop semi) with
                | some rel => semi + rel
                | none => len) := by
    intro r
    induction r with
    | zero =>
      intro semi loc hr hle h0 h4 h5
      have hseq : semi = len := by omega
      have hdropnil : d.drop semi = [] := by
        rw [hseq]
        apply List.drop_eq_nil_of_le
        omega
      have hfs : GlTF.B64.firstSemiFrom 0 (d.drop semi) = none := by
        rw [hdropnil, GlTF.B64.firstSemiFrom.eq_1]
      have hcondFirst : EvE Gen.prog ⟨loc, m, ro⟩
          (.bin .lt (some IntTy.u64) (.var 5) (.var 4))
          (boolVal (decide (semi < len))) :=
        EvE.bin (EvE.var h5) (EvE.var h4)
          (evalBin_lt_u64 semi len (by omega) hlen64)
      have hfalse : decide (semi < len) = false :=
        decide_eq_false_iff_not.mpr (by omega)
      have hExp : truthy (boolVal (decide (semi < len))) = .ok false := by
        rw [truthy_boolVal]; exact congrArg Res.ok hfalse
      have hcond : EvE Gen.prog ⟨loc, m, ro⟩ parseSemiCond (boolVal false) :=
        EvE.land_false hcondFirst hExp
      have hbrk : ExS Gen.prog ⟨loc, m, ro⟩
          (.ite parseSemiCond (.set 5 parseSemiIncr) .brk) .brk ⟨loc, m, ro⟩ :=
        ExS.ite (bc := false) hcond (truthy_boolVal false) ExS.brk
      have hloop : ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__parse_data_uri_loop0 .normal
          ⟨loc, m, ro⟩ := by
        rw [parseSemiLoop_eq]
        exact ExS.loop_brk (body := .ite parseSemiCond (.set 5 parseSemiIncr) .brk)
          (step := .skip) hbrk
      refine ⟨semi, ?_, ?_⟩
      · have hupd : loc.upd 5 (.int IntTy.u64 semi) = loc :=
          Locals.upd_of_eq loc 5 _ h5
        rw [hupd]
        exact hloop
      · rw [hfs]; omega
    | succ r ih =>
      intro semi loc hr hle h0 h4 h5
      have hslt : semi < len := by omega
      have hdrop_cons : d.drop semi = d[semi] :: d.drop (semi + 1) := by
        have hlt : semi < d.length := by omega
        exact List.drop_eq_getElem_cons hlt
      have hbytes : blk[uo + semi]? = some d[semi] := by
        have h1 := getElem?_take_drop_slice hd (by omega : semi < len)
        have hlt : semi < d.length := by omega
        rw [List.getElem?_eq_getElem hlt] at h1
        exact h1
      have hcondFirst : EvE Gen.prog ⟨loc, m, ro⟩
          (.bin .lt (some IntTy.u64) (.var 5) (.var 4))
          (boolVal (decide (semi < len))) :=
        EvE.bin (EvE.var h5) (EvE.var h4)
          (evalBin_lt_u64 semi len (by omega) hlen64)
      have htrue : decide (semi < len) = true := decide_eq_true_eq.mpr hslt
      have hExp : truthy (boolVal (decide (semi < len))) = .ok true := by
        rw [truthy_boolVal]; exact congrArg Res.ok htrue
      have hne := evSemiNe59 loc m ro ub uo semi blk d[semi] h0 h5 hm (by omega) hbytes
      by_cases hc : d[semi] = 0x3b
      · have hneFalse : decide (d[semi].toNat ≠ 59) = false := by
          rw [hc]; decide
        have hneExp : truthy (boolVal (decide (d[semi].toNat ≠ 59))) = .ok false := by
          rw [truthy_boolVal]; exact congrArg Res.ok hneFalse
        have hcond : EvE Gen.prog ⟨loc, m, ro⟩ parseSemiCond (boolVal false) :=
          EvE.land_true hcondFirst hExp hne hneExp
        have hbrk : ExS Gen.prog ⟨loc, m, ro⟩
            (.ite parseSemiCond (.set 5 parseSemiIncr) .brk) .brk ⟨loc, m, ro⟩ :=
          ExS.ite (bc := false) hcond (truthy_boolVal false) ExS.brk
        have hloop : ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__parse_data_uri_loop0 .normal
            ⟨loc, m, ro⟩ := by
          rw [parseSemiLoop_eq]
          exact ExS.loop_brk (body := .ite parseSemiCond (.set 5 parseSemiIncr) .brk)
            (step := .skip) hbrk
        refine ⟨semi, ?_, ?_⟩
        · have hupd : loc.upd 5 (.int IntTy.u64 semi) = loc :=
            Locals.upd_of_eq loc 5 _ h5
          rw [hupd]
          exact hloop
        · rw [hdrop_cons, GlTF.B64.firstSemiFrom.eq_2]
          simp [hc]
      · have hct : d[semi].toNat ≠ 59 := by
          intro h
          apply hc
          have hof : UInt8.ofNat d[semi].toNat = d[semi] := u8_ofNat_toNat d[semi]
          rw [h] at hof
          exact hof.symm
        have hneTrue : decide (d[semi].toNat ≠ 59) = true :=
          decide_eq_true_eq.mpr hct
        have hneExp : truthy (boolVal (decide (d[semi].toNat ≠ 59))) = .ok true := by
          rw [truthy_boolVal]; exact congrArg Res.ok hneTrue
        have hcond : EvE Gen.prog ⟨loc, m, ro⟩ parseSemiCond (boolVal true) :=
          EvE.land_true hcondFirst hExp hne hneExp
        have hinc : EvE Gen.prog ⟨loc, m, ro⟩ parseSemiIncr
            (.int IntTy.u64 (semi + 1)) :=
          evIncU64Var loc m ro 5 semi (by omega) h5
        have hset : ExS Gen.prog ⟨loc, m, ro⟩ (.set 5 parseSemiIncr) .normal
            ⟨loc.upd 5 (.int IntTy.u64 (semi + 1)), m, ro⟩ :=
          ExS.set hinc
        have hbody : ExS Gen.prog ⟨loc, m, ro⟩
            (.ite parseSemiCond (.set 5 parseSemiIncr) .brk) .normal
            ⟨loc.upd 5 (.int IntTy.u64 (semi + 1)), m, ro⟩ :=
          ExS.ite (bc := true) hcond (truthy_boolVal true) hset
        have h0' : (loc.upd 5 (.int IntTy.u64 (semi + 1))) 0 = some (.ptr ub uo) := by
          simpa [Locals.upd] using h0
        have h4' : (loc.upd 5 (.int IntTy.u64 (semi + 1))) 4 =
            some (.int IntTy.u64 len) := by
          simpa [Locals.upd] using h4
        have h5' : (loc.upd 5 (.int IntTy.u64 (semi + 1))) 5 =
            some (.int IntTy.u64 (semi + 1)) := by
          simp [Locals.upd]
        have htail := ih (semi + 1) (loc.upd 5 (.int IntTy.u64 (semi + 1)))
          (by omega) (by omega) h0' h4' h5'
        obtain ⟨semi2, hloop2, hspec2⟩ := htail
        have hloop : ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__parse_data_uri_loop0 .normal
            ⟨loc.upd 5 (.int IntTy.u64 semi2), m, ro⟩ := by
          rw [parseSemiLoop_eq]
          have hnext := ExS.loop_next
            (body := .ite parseSemiCond (.set 5 parseSemiIncr) .brk) (step := .skip)
            hbody (Or.inl rfl) ExS.skip hloop2
          simpa [Locals.upd] using hnext
        refine ⟨semi2, hloop, ?_⟩
        have hfs : GlTF.B64.firstSemiFrom 0 (d.drop semi) =
            (GlTF.B64.firstSemiFrom 0 (d.drop (semi + 1))).map (fun r => r + 1) := by
          rw [hdrop_cons, GlTF.B64.firstSemiFrom.eq_2]
          simp only [hc, if_false, Nat.zero_add]
          rw [firstSemiFrom_shift 1 (d.drop (semi + 1))]
        cases hfind : GlTF.B64.firstSemiFrom 0 (d.drop (semi + 1)) with
        | none =>
          rw [hfind] at hspec2
          rw [hspec2, hfs, hfind]
          simp
        | some rel =>
          rw [hfind] at hspec2
          rw [hspec2, hfs, hfind]
          simp only [Option.map_some]
          change semi + 1 + rel = semi + (rel + 1)
          omega

  exact main (len - semi) semi loc rfl hle h0 h4 h5

def parseMimeCond : Expr :=
  .bin .lt (some IntTy.u64) (.var 7) (.var 6)

def parseMimeStore : Stmt :=
  .store (Ty.int IntTy.i8)
    (.index (.field (.var 2) 16) (.var 7) 1)
    (.load (Ty.int IntTy.i8)
      (.index (.var 0) (.bin .add (some IntTy.u64) (.var 3) (.var 7)) 1))

def parseMimeIncr : Expr :=
  .cast IntTy.u64 (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var 7))
    (.const (.int IntTy.u64 1)))

theorem parseMimeLoop_eq : Gen.tg3__parse_data_uri_loop1 =
    .loop (.ite parseMimeCond parseMimeStore .brk) (.set 7 parseMimeIncr) := rfl

theorem parseMimeLoop_exs
    (loc : Locals) (m : Mem) (ro : Bool) (ub uo rb roff p mlen i : Nat)
    (ublk rblk0 mime : Block)
    (h0 : loc 0 = some (.ptr ub uo))
    (h2 : loc 2 = some (.ptr rb roff))
    (h3 : loc 3 = some (.int IntTy.u64 p))
    (h6 : loc 6 = some (.int IntTy.u64 mlen))
    (h7 : loc 7 = some (.int IntTy.u64 i))
    (hm_u : m ub = some ublk) (hm_r : m rb = some rblk0)
    (hdisj : ub ≠ rb)
    (hmime : List.take mlen (List.drop (uo + p) ublk) = mime)
    (hub : uo + p + mlen ≤ ublk.length)
    (hrb : roff + 16 + mlen ≤ rblk0.length)
    (hpi64 : p + mlen < 18446744073709551616)
    (hmlen_lt2 : mlen ≤ 64)
    (hi : i ≤ mlen) (hro : ro = false) :
    ∃ loc', ExS Gen.prog
        ⟨loc, m.upd rb (splice rblk0 (roff + 16) (mime.take i)), ro⟩
        Gen.tg3__parse_data_uri_loop1 .normal
        ⟨loc', m.upd rb (splice rblk0 (roff + 16) mime), ro⟩ ∧
      loc' = loc.upd 7 (.int IntTy.u64 mlen) := by
  have hmimelen : mime.length = mlen := by
    rw [← hmime, List.length_take, List.length_drop]
    omega
  have main : ∀ r (i : Nat) (loc : Locals),
      mlen - i = r → i ≤ mlen →
      loc 0 = some (.ptr ub uo) →
      loc 2 = some (.ptr rb roff) →
      loc 3 = some (.int IntTy.u64 p) →
      loc 6 = some (.int IntTy.u64 mlen) →
      loc 7 = some (.int IntTy.u64 i) →
      ∃ loc', ExS Gen.prog
          ⟨loc, m.upd rb (splice rblk0 (roff + 16) (mime.take i)), ro⟩
          Gen.tg3__parse_data_uri_loop1 .normal
          ⟨loc', m.upd rb (splice rblk0 (roff + 16) mime), ro⟩ ∧
        loc' = loc.upd 7 (.int IntTy.u64 mlen) := by
    intro r
    induction r with
    | zero =>
      intro i loc hr hi0 h0 h2 h3 h6 h7
      have hieq : i = mlen := by omega
      have htake : mime.take i = mime := by
        rw [hieq]; exact List.take_of_length_le (by omega)
      have hcond : EvE Gen.prog
          ⟨loc, m.upd rb (splice rblk0 (roff + 16) (mime.take i)), ro⟩
          parseMimeCond (boolVal (decide (i < mlen))) :=
        EvE.bin (EvE.var h7) (EvE.var h6)
          (evalBin_lt_u64 i mlen (by omega) (by omega))
      have hfalse : decide (i < mlen) = false :=
        decide_eq_false_iff_not.mpr (by omega)
      have hExp : truthy (boolVal (decide (i < mlen))) = .ok false := by
        rw [truthy_boolVal]; exact congrArg Res.ok hfalse
      have hbrk : ExS Gen.prog
          ⟨loc, m.upd rb (splice rblk0 (roff + 16) (mime.take i)), ro⟩
          (.ite parseMimeCond parseMimeStore .brk) .brk
          ⟨loc, m.upd rb (splice rblk0 (roff + 16) (mime.take i)), ro⟩ :=
        ExS.ite (bc := false) hcond hExp ExS.brk
      have hloop : ExS Gen.prog
          ⟨loc, m.upd rb (splice rblk0 (roff + 16) (mime.take i)), ro⟩
          Gen.tg3__parse_data_uri_loop1 .normal
          ⟨loc, m.upd rb (splice rblk0 (roff + 16) (mime.take i)), ro⟩ := by
        rw [parseMimeLoop_eq]
        exact ExS.loop_brk (body := .ite parseMimeCond parseMimeStore .brk)
          (step := .set 7 parseMimeIncr) hbrk
      refine ⟨loc, ?_, ?_⟩
      · simpa [htake] using hloop
      · have hupd : loc.upd 7 (.int IntTy.u64 mlen) = loc := by
          rw [← hieq]; exact Locals.upd_of_eq loc 7 _ h7
        exact hupd.symm
    | succ r ih =>
      intro i loc hr hi0 h0 h2 h3 h6 h7
      have hilt : i < mlen := by omega
      let idxE : Expr := .bin .add (some IntTy.u64) (.var 3) (.var 7)
      have hidxVal : EvE Gen.prog
          ⟨loc, m.upd rb (splice rblk0 (roff + 16) (mime.take i)), ro⟩
          idxE (.int IntTy.u64 (p + i)) := by
        have hadd0 := evalBin_add_u64_t3 p i (by omega) (by omega)
        have hmod : (p + i) % 18446744073709551616 = p + i := by
          apply Nat.mod_eq_of_lt; omega
        rw [hmod] at hadd0
        exact EvE.bin (EvE.var h3) (EvE.var h7) hadd0
      let curblk := splice rblk0 (roff + 16) (mime.take i)
      have hcur_len : curblk.length = rblk0.length := by
        apply splice_length
        have := List.length_take_le i mime
        omega
      have hmcur_u : (m.upd rb curblk) ub = some ublk := by
        rw [Mem.upd_ne _ _ hdisj]; exact hm_u
      have hmcur_r : (m.upd rb curblk) rb = some curblk := Mem.upd_same _ _ _
      have hbyte_idx : ∀ k, k < i → (mime.take i)[k]? = mime[k]? := by
        intro k hk
        rw [List.getElem?_take]
        simp [hk]
      have hbyte : ublk[uo + (p + i)]? = some mime[i] := by
        have h1 := getElem?_take_drop_slice hmime hilt
        have hlt : i < mime.length := by omega
        rw [List.getElem?_eq_getElem hlt] at h1
        -- h1: ublk[uo + p + i]? = some mime[i]
        have hidx : uo + (p + i) = uo + p + i := by omega
        rw [hidx]
        exact h1
      have hptrSrc : EvE Gen.prog
          ⟨loc, m.upd rb curblk, ro⟩
          (.index (.var 0) idxE 1) (.ptr ub (uo + (p + i))) :=
        evIndexCharPtr loc (m.upd rb curblk) ro ub uo (p + i) idxE ublk h0
          hidxVal hmcur_u (by omega)
      have hsrc : EvE Gen.prog ⟨loc, m.upd rb curblk, ro⟩
          (.load (Ty.int IntTy.i8) (.index (.var 0) idxE 1))
          (.int IntTy.i8 mime[i].toNat) :=
        EvE.load hptrSrc (load_i8_byte (m.upd rb curblk) ub ublk (uo + (p + i))
          mime[i] hmcur_u (by omega) hbyte)
      -- evaluate store address
      have hfield : EvE Gen.prog ⟨loc, m.upd rb curblk, ro⟩
          (.field (.var 2) 16) (.ptr rb (roff + 16)) := by
        refine EvE.field (EvE.var h2) ?_
        simp [ptrAddN, hmcur_r, hcur_len, hrb]
        omega
      have hdst : EvE Gen.prog ⟨loc, m.upd rb curblk, ro⟩
          (.index (.field (.var 2) 16) (.var 7) 1) (.ptr rb (roff + 16 + i)) := by
        refine EvE.index hfield (EvE.var h7) ?_
        simp [IntTy.u64, ptrAddN, hmcur_r, hcur_len, Nat.mul_one, hrb]
        omega
      have hstoreEq :
          C.store (m.upd rb curblk) (.int IntTy.i8) (.ptr rb (roff + 16 + i))
            (.int IntTy.i8 mime[i].toNat) =
          .ok ((m.upd rb curblk).upd rb
            (splice curblk (roff + 16 + i) [(mime[i].toNat).toUInt8])) :=
        store_i8_byte (m.upd rb curblk) rb (roff + 16 + i) curblk hmcur_r
          mime[i].toNat (by omega) (UInt8.toNat_lt mime[i])
      have hstore : ExS Gen.prog ⟨loc, m.upd rb curblk, ro⟩
          parseMimeStore .normal
          ⟨loc, (m.upd rb curblk).upd rb
            (splice curblk (roff + 16 + i) [(mime[i].toNat).toUInt8]), ro⟩ :=
        ExS.store hdst hsrc hro hstoreEq
      -- identify the updated block with splice ... (mime.take (i+1))
      have hbyteEq : (mime[i].toNat).toUInt8 = mime[i] := by
        simp [Nat.toUInt8]
      have htakeSucc : mime.take (i + 1) = mime.take i ++ [mime[i]] := by
        rw [List.take_add_one]
        have hlt : i < mime.length := by omega
        rw [List.getElem?_eq_getElem hlt]
        simp
      have hnewblk : (m.upd rb curblk).upd rb
          (splice curblk (roff + 16 + i) [(mime[i].toNat).toUInt8]) =
          m.upd rb (splice rblk0 (roff + 16) (mime.take (i + 1))) := by
        rw [Mem.upd_upd]
        change m.upd rb (splice (splice rblk0 (roff + 16) (mime.take i))
          (roff + 16 + i) [(mime[i].toNat).toUInt8]) =
          m.upd rb (splice rblk0 (roff + 16) (mime.take (i + 1)))
        rw [hbyteEq]
        have hlen_take : (mime.take i).length = i := by
          rw [List.length_take]; omega
        rw [show roff + 16 + i = roff + 16 + (mime.take i).length by rw [hlen_take]]
        rw [splice_append]
        · rw [← htakeSucc]
        · have := List.length_take_le i mime
          simp only [List.length_singleton]
          omega
      rw [hnewblk] at hstore
      have hcond : EvE Gen.prog
          ⟨loc, m.upd rb (splice rblk0 (roff + 16) (mime.take i)), ro⟩
          parseMimeCond (boolVal (decide (i < mlen))) :=
        EvE.bin (EvE.var h7) (EvE.var h6)
          (evalBin_lt_u64 i mlen (by omega) (by omega))
      have htrue : decide (i < mlen) = true := decide_eq_true_eq.mpr hilt
      have hExp : truthy (boolVal (decide (i < mlen))) = .ok true := by
        rw [truthy_boolVal]; exact congrArg Res.ok htrue
      have hbody : ExS Gen.prog
          ⟨loc, m.upd rb (splice rblk0 (roff + 16) (mime.take i)), ro⟩
          (.ite parseMimeCond parseMimeStore .brk) .normal
          ⟨loc, m.upd rb (splice rblk0 (roff + 16) (mime.take (i + 1))), ro⟩ :=
        ExS.ite (bc := true) hcond hExp hstore
      have hinc : EvE Gen.prog
          ⟨loc, m.upd rb (splice rblk0 (roff + 16) (mime.take (i + 1))), ro⟩
          parseMimeIncr (.int IntTy.u64 (i + 1)) :=
        evIncU64Var loc (m.upd rb (splice rblk0 (roff + 16) (mime.take (i + 1))))
          ro 7 i (by omega) h7
      have hset : ExS Gen.prog
          ⟨loc, m.upd rb (splice rblk0 (roff + 16) (mime.take (i + 1))), ro⟩
          (.set 7 parseMimeIncr) .normal
          ⟨loc.upd 7 (.int IntTy.u64 (i + 1)),
           m.upd rb (splice rblk0 (roff + 16) (mime.take (i + 1))), ro⟩ :=
        ExS.set hinc
      have h0' : (loc.upd 7 (.int IntTy.u64 (i + 1))) 0 = some (.ptr ub uo) := by
        simpa [Locals.upd] using h0
      have h2' : (loc.upd 7 (.int IntTy.u64 (i + 1))) 2 = some (.ptr rb roff) := by
        simpa [Locals.upd] using h2
      have h3' : (loc.upd 7 (.int IntTy.u64 (i + 1))) 3 =
          some (.int IntTy.u64 p) := by
        simpa [Locals.upd] using h3
      have h6' : (loc.upd 7 (.int IntTy.u64 (i + 1))) 6 =
          some (.int IntTy.u64 mlen) := by
        simpa [Locals.upd] using h6
      have h7' : (loc.upd 7 (.int IntTy.u64 (i + 1))) 7 =
          some (.int IntTy.u64 (i + 1)) := by
        simp [Locals.upd]
      have htail := ih (i + 1) (loc.upd 7 (.int IntTy.u64 (i + 1)))
        (by omega) (by omega) h0' h2' h3' h6' h7'
      obtain ⟨locT, hloopT, hlocT⟩ := htail
      have hloop : ExS Gen.prog
          ⟨loc, m.upd rb (splice rblk0 (roff + 16) (mime.take i)), ro⟩
          Gen.tg3__parse_data_uri_loop1 .normal
          ⟨locT, m.upd rb (splice rblk0 (roff + 16) mime), ro⟩ := by
        rw [parseMimeLoop_eq]
        exact ExS.loop_next
          (body := .ite parseMimeCond parseMimeStore .brk) (step := .set 7 parseMimeIncr)
          hbody (Or.inl rfl) hset hloopT
      refine ⟨locT, hloop, ?_⟩
      rw [hlocT]
      simp [Locals.upd]
  exact main (mlen - i) i loc rfl hi h0 h2 h3 h6 h7

def parseHeadCond : Expr :=
  .lor (.lor (.un .lnot IntTy.i32 (.var 0))
      (.bin .lt (some IntTy.u32) (.var 1) (.const (.int IntTy.u32 5))))
    (.bin .ne (some IntTy.i32)
      (.memcmp (.var 0) (.const (.ptr 4096 0))
        (.cast IntTy.u64 (.const (.int IntTy.i32 5))))
      (.const (.int IntTy.i32 0)))

def parseRet0 : Stmt := .ret (some (.const (.int IntTy.i32 0)))

def parseBase64Cond : Expr :=
  .lor
    (.bin .lt (some IntTy.u64)
      (.bin .sub (some IntTy.u64) (.var 4) (.var 3))
      (.cast IntTy.u64 (.const (.int IntTy.u32 7))))
    (.bin .ne (some IntTy.i32)
      (.memcmp (.index (.var 0) (.var 3) 1) (.const (.ptr 4096 139))
        (.cast IntTy.u64 (.const (.int IntTy.i32 7))))
      (.const (.int IntTy.i32 0)))

def parseDataUriBody : Stmt := (.seq (.ite (.lor (.lor (.un .lnot ⟨32, true⟩ (.var 0)) (.bin .lt (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 5)))) (.bin .ne (some ⟨32, true⟩) (.memcmp (.var 0) (.const (.ptr 4096 0)) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 5)))) (.const (.int ⟨32, true⟩ 0)))) (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip) (.seq (.set 3 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) (.seq (.set 4 (.cast ⟨64, false⟩ (.var 1))) (.seq (.set 5 (.var 3)) (.seq Gen.tg3__parse_data_uri_loop0 (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 5) (.var 4)) (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip) (.seq (.set 6 (.bin .sub (some ⟨64, false⟩) (.var 5) (.var 3))) (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 6) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 64)))) (.set 6 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 63)))) .skip) (.seq (.seq (.set 7 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) Gen.tg3__parse_data_uri_loop1) (.seq (.store (.int ⟨8, true⟩) (.index (.field (.var 2) 16) (.var 6) 1) (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 0)))) (.seq (.set 3 (.bin .add (some ⟨64, false⟩) (.var 5) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))) (.seq (.ite (.lor (.bin .lt (some ⟨64, false⟩) (.bin .sub (some ⟨64, false⟩) (.var 4) (.var 3)) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) (.bin .ne (some ⟨32, true⟩) (.memcmp (.index (.var 0) (.var 3) 1) (.const (.ptr 4096 139)) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 7)))) (.const (.int ⟨32, true⟩ 0)))) (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip) (.seq (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7))))))) (.seq (.store .ptr (.field (.var 2) 0) (.index (.var 0) (.var 3) 1)) (.seq (.store (.int ⟨64, false⟩) (.field (.var 2) 8) (.bin .sub (some ⟨64, false⟩) (.var 4) (.var 3))) (.ret (some (.const (.int ⟨32, true⟩ 1)))))))))))))))))))

theorem parse_data_uri_body_eq : Gen.tg3__parse_data_uri.body = parseDataUriBody := rfl

def parseAfterLoop0 : Stmt := (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 5) (.var 4)) (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip) (.seq (.set 6 (.bin .sub (some ⟨64, false⟩) (.var 5) (.var 3))) (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 6) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 64)))) (.set 6 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 63)))) .skip) (.seq (.seq (.set 7 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) Gen.tg3__parse_data_uri_loop1) (.seq (.store (.int ⟨8, true⟩) (.index (.field (.var 2) 16) (.var 6) 1) (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 0)))) (.seq (.set 3 (.bin .add (some ⟨64, false⟩) (.var 5) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))) (.seq (.ite (.lor (.bin .lt (some ⟨64, false⟩) (.bin .sub (some ⟨64, false⟩) (.var 4) (.var 3)) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7)))) (.bin .ne (some ⟨32, true⟩) (.memcmp (.index (.var 0) (.var 3) 1) (.const (.ptr 4096 139)) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 7)))) (.const (.int ⟨32, true⟩ 0)))) (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip) (.seq (.set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 3)) (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7))))))) (.seq (.store .ptr (.field (.var 2) 0) (.index (.var 0) (.var 3) 1)) (.seq (.store (.int ⟨64, false⟩) (.field (.var 2) 8) (.bin .sub (some ⟨64, false⟩) (.var 4) (.var 3))) (.ret (some (.const (.int ⟨32, true⟩ 1))))))))))))))

theorem parse_data_uri_body_cons : parseDataUriBody =
    .seq (.ite (.lor (.lor (.un .lnot ⟨32, true⟩ (.var 0)) (.bin .lt (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 5)))) (.bin .ne (some ⟨32, true⟩) (.memcmp (.var 0) (.const (.ptr 4096 0)) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 5)))) (.const (.int ⟨32, true⟩ 0)))) (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip) (.seq (.set 3 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 5)))) (.seq (.set 4 (.cast ⟨64, false⟩ (.var 1))) (.seq (.set 5 (.var 3)) (.seq Gen.tg3__parse_data_uri_loop0 parseAfterLoop0)))) := rfl


theorem take_drop_take_prefix {α : Type} (X : List α) (n k m : Nat)
    (h : k + m ≤ n) :
    List.take m (List.drop k (List.take n X)) = List.take m (List.drop k X) := by
  rw [List.take_drop, List.take_drop, List.take_take, Nat.min_eq_left h]

theorem lit_prefix_take5 : List.take 5 Gen.literals = GlTF.B64.dataUriPrefix := by decide
theorem lit_prefix_len : 5 ≤ Gen.literals.length := by decide
theorem lit_b64_take7 : List.take 7 (List.drop 139 Gen.literals) = GlTF.B64.base64Marker := by
  decide
theorem lit_b64_len : 139 + 7 ≤ Gen.literals.length := by decide

def parseResultBlock (rblk : Block) (roff ub uo : Nat)
    (o : GlTF.B64.DataUriOutcome) : Block :=
  match o with
  | .failStart => rblk
  | .failNoSemi => rblk
  | .failBase64 mime => splice rblk (roff + 16) (mime ++ [0])
  | .ok mime ds dl =>
      splice (splice (splice rblk (roff + 16) (mime ++ [0])) roff
        (encodeLE 8 (ptrPack (.ptr ub (uo + ds))))) (roff + 8) (encodeLE 8 dl)

theorem evalUn_lnot_true (v : Val) (h : truthy v = .ok false) :
    evalUn .lnot IntTy.i32 v = .ok (boolVal true) := by
  simp [evalUn, h]

theorem evalUn_lnot_false (v : Val) (h : truthy v = .ok true) :
    evalUn .lnot IntTy.i32 v = .ok (boolVal false) := by
  simp [evalUn, h]

theorem parseHeadCond_false
    (loc : Locals) (m : Mem) (ro : Bool) (ub uo len : Nat) (blk : Block)
    (h0 : loc 0 = some (.ptr ub uo))
    (h1 : loc 1 = some (.int IntTy.u32 len))
    (hm : m ub = some blk)
    (hlit : m 4096 = some Gen.literals)
    (hlen32 : len < 4294967296)
    (hbound : uo + len ≤ blk.length)
    (hlen5 : 5 ≤ len)
    (hpref : List.take 5 (List.take len (List.drop uo blk)) = GlTF.B64.dataUriPrefix) :
    EvE Gen.prog ⟨loc, m, ro⟩ parseHeadCond (boolVal false) := by
  have hvar0 : EvE Gen.prog ⟨loc, m, ro⟩ (.var 0) (.ptr ub uo) := EvE.var h0
  have hlnot : EvE Gen.prog ⟨loc, m, ro⟩ (.un .lnot IntTy.i32 (.var 0))
      (boolVal false) :=
    EvE.un hvar0 (evalUn_lnot_false _ ((by simp [truthy])))
  have hlt : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .lt (some IntTy.u32) (.var 1) (.const (.int IntTy.u32 5)))
      (boolVal false) := by
    refine EvE.bin (EvE.var h1) (EvE.const _) ?_
    have := evalBin_lt_u32 len 5 hlen32 (by decide)
    rw [this]
    have hn : ¬ len < 5 := by omega
    simp [boolVal, decide_eq_false_iff_not.mpr hn]
  have hfirst : EvE Gen.prog ⟨loc, m, ro⟩
      (.lor (.un .lnot IntTy.i32 (.var 0))
        (.bin .lt (some IntTy.u32) (.var 1) (.const (.int IntTy.u32 5))))
      (boolVal false) :=
    EvE.lor_false hlnot (truthy_boolVal false) hlt (truthy_boolVal false)
  -- memcmp
  have hna : uo + 5 ≤ blk.length := by omega
  obtain ⟨v, hmc, hv32⟩ :=
    memcmpAt_result_lt (m := m) (ba := ub) (bb := 4096) (oa := uo) (ob := 0) (n := 5)
      hm hlit hna (by simpa using lit_prefix_len)
  have hpref' : List.take 5 (List.drop uo blk) = GlTF.B64.dataUriPrefix := by
    have h := hpref
    rw [List.take_take, Nat.min_eq_left hlen5] at h
    exact h
  have hv0 : v = 0 := by
    apply (memcmpAt_zero_iff hm hlit hna (by simpa using lit_prefix_len) hmc).mpr
    rw [List.drop_zero, lit_prefix_take5]
    exact hpref'
  have hcast5 : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 5))) (.int IntTy.u64 5) :=
    EvE.cast (EvE.const _) evalCast_u64_i32_5
  have hcmp : EvE Gen.prog ⟨loc, m, ro⟩
      (.memcmp (.var 0) (.const (.ptr 4096 0))
        (.cast IntTy.u64 (.const (.int IntTy.i32 5)))) (.int IntTy.i32 v) :=
    EvE.memcmp hvar0 (EvE.const _) hcast5 hmc
  have hne : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .ne (some IntTy.i32)
        (.memcmp (.var 0) (.const (.ptr 4096 0))
          (.cast IntTy.u64 (.const (.int IntTy.i32 5))))
        (.const (.int IntTy.i32 0))) (boolVal false) := by
    refine EvE.bin hcmp (EvE.const _) ?_
    have hb := evalBin_ne_i32 v 0 hv32 (by decide)
    rw [hb]
    simp [boolVal, hv0]
  exact EvE.lor_false hfirst (truthy_boolVal false) hne (truthy_boolVal false)

theorem parseHeadCond_true_null
    (loc : Locals) (m : Mem) (ro : Bool)
    (h0 : loc 0 = some .null) :
    EvE Gen.prog ⟨loc, m, ro⟩ parseHeadCond (boolVal true) := by
  have hvar0 : EvE Gen.prog ⟨loc, m, ro⟩ (.var 0) .null := EvE.var h0
  have hnull : truthy .null = .ok false := by simp [truthy]
  have hlnot : EvE Gen.prog ⟨loc, m, ro⟩ (.un .lnot IntTy.i32 (.var 0))
      (boolVal true) :=
    EvE.un hvar0 (evalUn_lnot_true .null hnull)
  have hinner : EvE Gen.prog ⟨loc, m, ro⟩
      (.lor (.un .lnot IntTy.i32 (.var 0))
        (.bin .lt (some IntTy.u32) (.var 1) (.const (.int IntTy.u32 5))))
      (boolVal true) :=
    EvE.lor_true (b := .bin .lt (some IntTy.u32) (.var 1) (.const (.int IntTy.u32 5)))
      hlnot (truthy_boolVal true)
  exact EvE.lor_true (b := .bin .ne (some IntTy.i32)
      (.memcmp (.var 0) (.const (.ptr 4096 0))
        (.cast IntTy.u64 (.const (.int IntTy.i32 5))))
      (.const (.int IntTy.i32 0))) hinner (truthy_boolVal true)

theorem parseHeadCond_true_short'
    (loc : Locals) (m : Mem) (ro : Bool) (ub uo len : Nat)
    (h0 : loc 0 = some (.ptr ub uo))
    (h1 : loc 1 = some (.int IntTy.u32 len))
    (hlen32 : len < 4294967296)
    (hlenlt : len < 5) :
    EvE Gen.prog ⟨loc, m, ro⟩ parseHeadCond (boolVal true) := by
  have hvar0 : EvE Gen.prog ⟨loc, m, ro⟩ (.var 0) (.ptr ub uo) := EvE.var h0
  have hlnot : EvE Gen.prog ⟨loc, m, ro⟩ (.un .lnot IntTy.i32 (.var 0))
      (boolVal false) :=
    EvE.un hvar0 (evalUn_lnot_false _ (by simp [truthy]))
  have hlt : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .lt (some IntTy.u32) (.var 1) (.const (.int IntTy.u32 5)))
      (boolVal true) := by
    refine EvE.bin (EvE.var h1) (EvE.const _) ?_
    rw [evalBin_lt_u32 len 5 hlen32 (by decide)]
    simp [boolVal, decide_eq_true_eq.mpr hlenlt]
  have hinner : EvE Gen.prog ⟨loc, m, ro⟩
      (.lor (.un .lnot IntTy.i32 (.var 0))
        (.bin .lt (some IntTy.u32) (.var 1) (.const (.int IntTy.u32 5))))
      (boolVal true) :=
    EvE.lor_false hlnot (truthy_boolVal false) hlt (truthy_boolVal true)
  exact EvE.lor_true (b := .bin .ne (some IntTy.i32)
      (.memcmp (.var 0) (.const (.ptr 4096 0))
        (.cast IntTy.u64 (.const (.int IntTy.i32 5))))
      (.const (.int IntTy.i32 0))) hinner (truthy_boolVal true)

theorem parseHeadCond_true_prefix
    (loc : Locals) (m : Mem) (ro : Bool) (ub uo len : Nat) (blk : Block)
    (h0 : loc 0 = some (.ptr ub uo))
    (h1 : loc 1 = some (.int IntTy.u32 len))
    (hm : m ub = some blk)
    (hlit : m 4096 = some Gen.literals)
    (hlen32 : len < 4294967296)
    (hbound : uo + len ≤ blk.length)
    (hlen5 : 5 ≤ len)
    (hprefne : List.take 5 (List.take len (List.drop uo blk)) ≠
      GlTF.B64.dataUriPrefix) :
    EvE Gen.prog ⟨loc, m, ro⟩ parseHeadCond (boolVal true) := by
  have hvar0 : EvE Gen.prog ⟨loc, m, ro⟩ (.var 0) (.ptr ub uo) := EvE.var h0
  have hlnot : EvE Gen.prog ⟨loc, m, ro⟩ (.un .lnot IntTy.i32 (.var 0))
      (boolVal false) :=
    EvE.un hvar0 (evalUn_lnot_false _ (by simp [truthy]))
  have hlt : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .lt (some IntTy.u32) (.var 1) (.const (.int IntTy.u32 5)))
      (boolVal false) := by
    refine EvE.bin (EvE.var h1) (EvE.const _) ?_
    rw [evalBin_lt_u32 len 5 hlen32 (by decide)]
    have hn : ¬ len < 5 := by omega
    simp [boolVal, decide_eq_false_iff_not.mpr hn]
  have hfirst : EvE Gen.prog ⟨loc, m, ro⟩
      (.lor (.un .lnot IntTy.i32 (.var 0))
        (.bin .lt (some IntTy.u32) (.var 1) (.const (.int IntTy.u32 5))))
      (boolVal false) :=
    EvE.lor_false hlnot (truthy_boolVal false) hlt (truthy_boolVal false)
  have hna : uo + 5 ≤ blk.length := by omega
  obtain ⟨v, hmc, hv32⟩ :=
    memcmpAt_result_lt (m := m) (ba := ub) (bb := 4096) (oa := uo) (ob := 0) (n := 5)
      hm hlit hna (by simpa using lit_prefix_len)
  have hpref' : List.take 5 (List.take len (List.drop uo blk)) =
      List.take 5 (List.drop uo blk) := by
    rw [List.take_take, Nat.min_eq_left hlen5]
  have hvne : v ≠ 0 := by
    intro hv0
    apply hprefne
    have hz := (memcmpAt_zero_iff hm hlit hna (by simpa using lit_prefix_len) hmc).mp hv0
    rw [List.drop_zero, lit_prefix_take5] at hz
    rw [hpref', hz]
  have hcast5 : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 5))) (.int IntTy.u64 5) :=
    EvE.cast (EvE.const _) evalCast_u64_i32_5
  have hcmp : EvE Gen.prog ⟨loc, m, ro⟩
      (.memcmp (.var 0) (.const (.ptr 4096 0))
        (.cast IntTy.u64 (.const (.int IntTy.i32 5)))) (.int IntTy.i32 v) :=
    EvE.memcmp hvar0 (EvE.const _) hcast5 hmc
  have hne : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .ne (some IntTy.i32)
        (.memcmp (.var 0) (.const (.ptr 4096 0))
          (.cast IntTy.u64 (.const (.int IntTy.i32 5))))
        (.const (.int IntTy.i32 0))) (boolVal true) := by
    refine EvE.bin hcmp (EvE.const _) ?_
    rw [evalBin_ne_i32 v 0 hv32 (by decide)]
    simp [boolVal, decide_eq_true_eq.mpr hvne]
  exact EvE.lor_false hfirst (truthy_boolVal false) hne (truthy_boolVal true)

theorem evalCast_u64_i32_7 :
    evalCast IntTy.u64 (.int IntTy.i32 7) = .ok (.int IntTy.u64 7) := by
  simp [evalCast, IntTy.u64, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]

def parseBase64Ne : Expr :=
  .bin .ne (some IntTy.i32)
    (.memcmp (.index (.var 0) (.var 3) 1) (.const (.ptr 4096 139))
      (.cast IntTy.u64 (.const (.int IntTy.i32 7))))
    (.const (.int IntTy.i32 0))

theorem parseBase64Cond_short
    (loc : Locals) (m : Mem) (ro : Bool) (uo p len : Nat)
    (h3 : loc 3 = some (.int IntTy.u64 p))
    (h4 : loc 4 = some (.int IntTy.u64 len))
    (hp64 : p < 18446744073709551616)
    (hlen64 : len < 18446744073709551616)
    (hple : p ≤ len)
    (hshort : len - p < 7) :
    EvE Gen.prog ⟨loc, m, ro⟩ parseBase64Cond (boolVal true) := by
  have hsub : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .sub (some IntTy.u64) (.var 4) (.var 3)) (.int IntTy.u64 (len - p)) := by
    refine EvE.bin (EvE.var h4) (EvE.var h3) ?_
    rw [evalBin_sub_u64 len p hlen64 hp64]
    simp [hple]
  have hcast : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.u32 7))) (.int IntTy.u64 7) :=
    EvE.cast (EvE.const _) (evalCast_u64_u32_lt 7 (by decide))
  have hlt : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .lt (some IntTy.u64)
        (.bin .sub (some IntTy.u64) (.var 4) (.var 3))
        (.cast IntTy.u64 (.const (.int IntTy.u32 7))))
      (boolVal true) := by
    refine EvE.bin hsub hcast ?_
    rw [evalBin_lt_u64 (len - p) 7 (by omega) (by decide)]
    simp [boolVal, decide_eq_true_eq.mpr hshort]
  exact EvE.lor_true (b := parseBase64Ne) hlt (truthy_boolVal true)

theorem parseBase64Cond_mismatch
    (loc : Locals) (m : Mem) (ro : Bool) (ub uo p len : Nat) (blk : Block)
    (h0 : loc 0 = some (.ptr ub uo))
    (h3 : loc 3 = some (.int IntTy.u64 p))
    (h4 : loc 4 = some (.int IntTy.u64 len))
    (hm : m ub = some blk)
    (hlit : m 4096 = some Gen.literals)
    (hp64 : p < 18446744073709551616)
    (hlen64 : len < 18446744073709551616)
    (hple : p ≤ len)
    (hbound : uo + len ≤ blk.length)
    (h7 : p + 7 ≤ len)
    (hmarkne : List.take 7 (List.drop (uo + p) blk) ≠ GlTF.B64.base64Marker) :
    EvE Gen.prog ⟨loc, m, ro⟩ parseBase64Cond (boolVal true) := by
  have hsub : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .sub (some IntTy.u64) (.var 4) (.var 3)) (.int IntTy.u64 (len - p)) := by
    refine EvE.bin (EvE.var h4) (EvE.var h3) ?_
    rw [evalBin_sub_u64 len p hlen64 hp64]
    simp [hple]
  have hcast32 : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.u32 7))) (.int IntTy.u64 7) :=
    EvE.cast (EvE.const _) (evalCast_u64_u32_lt 7 (by decide))
  have hlt : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .lt (some IntTy.u64)
        (.bin .sub (some IntTy.u64) (.var 4) (.var 3))
        (.cast IntTy.u64 (.const (.int IntTy.u32 7))))
      (boolVal false) := by
    refine EvE.bin hsub hcast32 ?_
    rw [evalBin_lt_u64 (len - p) 7 (by omega) (by decide)]
    have hn : ¬ (len - p < 7) := by omega
    simp [boolVal, decide_eq_false_iff_not.mpr hn]
  have hptr : EvE Gen.prog ⟨loc, m, ro⟩
      (.index (.var 0) (.var 3) 1) (.ptr ub (uo + p)) :=
    evIndexCharPtr loc m ro ub uo p (.var 3) blk h0 (EvE.var h3) hm (by omega)
  have hcast7 : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 7))) (.int IntTy.u64 7) :=
    EvE.cast (EvE.const _) evalCast_u64_i32_7
  have hna : (uo + p) + 7 ≤ blk.length := by omega
  obtain ⟨v, hmc, hv32⟩ :=
    memcmpAt_result_lt (m := m) (ba := ub) (bb := 4096) (oa := uo + p) (ob := 139) (n := 7)
      hm hlit hna (by simpa using lit_b64_len)
  have hcmp : EvE Gen.prog ⟨loc, m, ro⟩
      (.memcmp (.index (.var 0) (.var 3) 1) (.const (.ptr 4096 139))
        (.cast IntTy.u64 (.const (.int IntTy.i32 7)))) (.int IntTy.i32 v) :=
    EvE.memcmp hptr (EvE.const _) hcast7 hmc
  have hvne : v ≠ 0 := by
    intro hv0
    apply hmarkne
    have hz := (memcmpAt_zero_iff hm hlit hna (by simpa using lit_b64_len) hmc).mp hv0
    rw [lit_b64_take7] at hz
    exact hz
  have hne : EvE Gen.prog ⟨loc, m, ro⟩ parseBase64Ne (boolVal true) := by
    refine EvE.bin hcmp (EvE.const _) ?_
    rw [evalBin_ne_i32 v 0 hv32 (by decide)]
    simp [boolVal, decide_eq_true_eq.mpr hvne]
  exact EvE.lor_false hlt (truthy_boolVal false) hne (truthy_boolVal true)

theorem parseBase64Cond_false
    (loc : Locals) (m : Mem) (ro : Bool) (ub uo p len : Nat) (blk : Block)
    (h0 : loc 0 = some (.ptr ub uo))
    (h3 : loc 3 = some (.int IntTy.u64 p))
    (h4 : loc 4 = some (.int IntTy.u64 len))
    (hm : m ub = some blk)
    (hlit : m 4096 = some Gen.literals)
    (hp64 : p < 18446744073709551616)
    (hlen64 : len < 18446744073709551616)
    (hple : p ≤ len)
    (hbound : uo + len ≤ blk.length)
    (h7 : p + 7 ≤ len)
    (hmark : List.take 7 (List.drop (uo + p) blk) = GlTF.B64.base64Marker) :
    EvE Gen.prog ⟨loc, m, ro⟩ parseBase64Cond (boolVal false) := by
  have hsub : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .sub (some IntTy.u64) (.var 4) (.var 3)) (.int IntTy.u64 (len - p)) := by
    refine EvE.bin (EvE.var h4) (EvE.var h3) ?_
    rw [evalBin_sub_u64 len p hlen64 hp64]
    simp [hple]
  have hcast32 : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.u32 7))) (.int IntTy.u64 7) :=
    EvE.cast (EvE.const _) (evalCast_u64_u32_lt 7 (by decide))
  have hlt : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .lt (some IntTy.u64)
        (.bin .sub (some IntTy.u64) (.var 4) (.var 3))
        (.cast IntTy.u64 (.const (.int IntTy.u32 7))))
      (boolVal false) := by
    refine EvE.bin hsub hcast32 ?_
    rw [evalBin_lt_u64 (len - p) 7 (by omega) (by decide)]
    have hn : ¬ (len - p < 7) := by omega
    simp [boolVal, decide_eq_false_iff_not.mpr hn]
  have hptr : EvE Gen.prog ⟨loc, m, ro⟩
      (.index (.var 0) (.var 3) 1) (.ptr ub (uo + p)) :=
    evIndexCharPtr loc m ro ub uo p (.var 3) blk h0 (EvE.var h3) hm (by omega)
  have hcast7 : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 7))) (.int IntTy.u64 7) :=
    EvE.cast (EvE.const _) evalCast_u64_i32_7
  have hna : (uo + p) + 7 ≤ blk.length := by omega
  obtain ⟨v, hmc, hv32⟩ :=
    memcmpAt_result_lt (m := m) (ba := ub) (bb := 4096) (oa := uo + p) (ob := 139) (n := 7)
      hm hlit hna (by simpa using lit_b64_len)
  have hcmp : EvE Gen.prog ⟨loc, m, ro⟩
      (.memcmp (.index (.var 0) (.var 3) 1) (.const (.ptr 4096 139))
        (.cast IntTy.u64 (.const (.int IntTy.i32 7)))) (.int IntTy.i32 v) :=
    EvE.memcmp hptr (EvE.const _) hcast7 hmc
  have hv0 : v = 0 := by
    apply (memcmpAt_zero_iff hm hlit hna (by simpa using lit_b64_len) hmc).mpr
    rw [lit_b64_take7]
    exact hmark
  have hne : EvE Gen.prog ⟨loc, m, ro⟩ parseBase64Ne (boolVal false) := by
    refine EvE.bin hcmp (EvE.const _) ?_
    rw [evalBin_ne_i32 v 0 hv32 (by decide)]
    simp [boolVal, hv0]
  exact EvE.lor_false hlt (truthy_boolVal false) hne (truthy_boolVal false)

theorem firstSemiFrom_some_bounds (k : Nat) (xs : List UInt8) (r : Nat)
    (h : GlTF.B64.firstSemiFrom k xs = some r) :
    k ≤ r ∧ r < k + xs.length := by
  induction xs generalizing k r with
  | nil =>
    rw [GlTF.B64.firstSemiFrom.eq_1] at h
    simp at h
  | cons b bs ih =>
    rw [GlTF.B64.firstSemiFrom.eq_2] at h
    by_cases hb : b = 0x3b
    · rw [if_pos hb] at h
      have hr : k = r := by injection h
      subst hr
      simp only [List.length_cons]
      omega
    · rw [if_neg hb] at h
      have hib := ih (k + 1) r h
      simp only [List.length_cons]
      omega

theorem firstSemiFrom_some_exists {k : Nat} {xs : List UInt8} {r : Nat}
    (h : GlTF.B64.firstSemiFrom k xs = none) : r < k + xs.length →
    ¬ GlTF.B64.firstSemiFrom k xs = some r := by
  intro hr hs; rw [h] at hs; simp at hs


theorem parseDataUri_eq_failStart (d : Block) (len : Nat)
    (hdlen : d.length = len)
    (hcond : ¬ (5 ≤ len ∧ List.take 5 d = GlTF.B64.dataUriPrefix)) :
    GlTF.B64.parseDataUri d len = .failStart := by
  unfold GlTF.B64.parseDataUri
  have htake : List.take len d = d := List.take_of_length_le (by omega)
  dsimp only
  rw [htake]
  rw [if_neg hcond]


theorem parseDataUri_eq_failNoSemi (d : Block) (len : Nat)
    (hdlen : d.length = len) (hlen5 : 5 ≤ len)
    (hpref : List.take 5 d = GlTF.B64.dataUriPrefix)
    (hfs : GlTF.B64.firstSemiFrom 0 (List.drop 5 d) = none) :
    GlTF.B64.parseDataUri d len = .failNoSemi := by
  unfold GlTF.B64.parseDataUri
  have htake : List.take len d = d := List.take_of_length_le (by omega)
  dsimp only
  rw [htake]
  rw [if_pos ⟨hlen5, hpref⟩]
  simp [hfs]


theorem parseDataUri_step (d : Block) (len : Nat)
    (hdlen : d.length = len) (hlen5 : 5 ≤ len)
    (hpref : List.take 5 d = GlTF.B64.dataUriPrefix)
    {rel : Nat} (hrel : GlTF.B64.firstSemiFrom 0 (List.drop 5 d) = some rel) :
    GlTF.B64.parseDataUri d len =
      let rest := List.drop 5 d
      let mime := List.take (min rel 63) rest
      let p := 5 + rel + 1
      if 7 ≤ len - p ∧ List.take 7 (List.drop p d) = GlTF.B64.base64Marker then
        .ok mime (p + 7) (len - (p + 7))
      else .failBase64 mime := by
  unfold GlTF.B64.parseDataUri
  have htake : List.take len d = d := List.take_of_length_le (by omega)
  dsimp only
  rw [htake]
  rw [if_pos ⟨hlen5, hpref⟩]
  simp only [hrel]

theorem parse_data_uri_null_correct
    (loc : Locals) (m : Mem) (len rb roff : Nat) (rblk : Block)
    (h0 : loc 0 = some .null)
    (h1 : loc 1 = some (.int IntTy.u32 len))
    (h2 : loc 2 = some (.ptr rb roff))
    (hm_r : m rb = some rblk) :
    ∃ locF, ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3__parse_data_uri.body
        (.ret (some (.int IntTy.i32 0)))
        ⟨locF, m, false⟩ := by
  rw [parse_data_uri_body_eq]
  have hcond := parseHeadCond_true_null loc m false h0
  refine ⟨loc, ?_⟩
  apply ExS.seq_ret
  exact ExS.ite (bc := true) hcond (truthy_boolVal true) (ExS.ret (EvE.const _))

theorem parse_data_uri_ptr_correct
    (loc : Locals) (m : Mem) (ub uo len rb roff : Nat) (blk rblk : Block)
    (h0 : loc 0 = some (.ptr ub uo))
    (h1 : loc 1 = some (.int IntTy.u32 len))
    (h2 : loc 2 = some (.ptr rb roff))
    (hm_u : m ub = some blk) (hm_r : m rb = some rblk)
    (hlit : m 4096 = some Gen.literals)
    (hdisj : ub ≠ rb) (hrlit : rb ≠ 4096)
    (hlen32 : len < 4294967296)
    (hub : uo + len ≤ blk.length)
    (hrb : roff + 80 ≤ rblk.length) :
    ∃ locF, ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3__parse_data_uri.body
        (.ret (some (.int IntTy.i32
          (GlTF.B64.parseDataUri (List.take len (List.drop uo blk)) len).code)))
        ⟨locF, m.upd rb (parseResultBlock rblk roff ub uo
          (GlTF.B64.parseDataUri (List.take len (List.drop uo blk)) len)), false⟩ := by
  let d : Block := List.take len (List.drop uo blk)
  have hdlen : d.length = len := by
    dsimp only [d]
    rw [List.length_take, List.length_drop]
    omega
  change ∃ locF, ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3__parse_data_uri.body
      (.ret (some (.int IntTy.i32 (GlTF.B64.parseDataUri d len).code)))
      ⟨locF, m.upd rb (parseResultBlock rblk roff ub uo
        (GlTF.B64.parseDataUri d len)), false⟩
  rw [parse_data_uri_body_eq]
  by_cases hlen5 : 5 ≤ len
  · by_cases hprefok : List.take 5 d = GlTF.B64.dataUriPrefix
    · -- prefix check passed: continue through the parsing stages
      have hprefne : List.take 5 (List.take len (List.drop uo blk)) =
          GlTF.B64.dataUriPrefix := by
        simpa [d] using hprefok
      have hcondHead := parseHeadCond_false loc m false ub uo len blk h0 h1 hm_u hlit
        hlen32 hub hlen5 hprefne
      have hhead : ExS Gen.prog ⟨loc, m, false⟩
          (.ite parseHeadCond parseRet0 .skip) .normal ⟨loc, m, false⟩ :=
        ExS.ite (bc := false) hcondHead (truthy_boolVal false) ExS.skip
      let loc1 : Locals := loc.upd 3 (.int IntTy.u64 5)
      let loc2 : Locals := loc1.upd 4 (.int IntTy.u64 len)
      let loc3 : Locals := loc2.upd 5 (.int IntTy.u64 5)
      obtain ⟨semi, hloop0, hsemiSpec⟩ :=
        parseSemiLoop_exs loc3 m false ub uo len 5 blk d
          (by simp [loc3, loc2, loc1, Locals.upd, h0])
          (by simp [loc3, loc2, loc1, Locals.upd])
          (by simp [loc3, Locals.upd])
          hm_u (by rfl) hdlen hub (by omega) hlen5
      let loc4 : Locals := loc3.upd 5 (.int IntTy.u64 semi)
      have hset3 : ExS Gen.prog ⟨loc, m, false⟩
          (.set 3 (.cast IntTy.u64 (.const (.int IntTy.u32 5)))) .normal
          ⟨loc1, m, false⟩ :=
        ExS.set (v := .int IntTy.u64 5)
          (EvE.cast (EvE.const _) (evalCast_u64_u32_lt 5 (by decide)))
      have hset4 : ExS Gen.prog ⟨loc1, m, false⟩
          (.set 4 (.cast IntTy.u64 (.var 1))) .normal ⟨loc2, m, false⟩ := by
        refine ExS.set (v := .int IntTy.u64 len) ?_
        refine EvE.cast (EvE.var ?_) (evalCast_u64_u32_lt len hlen32)
        simp [loc1, Locals.upd, h1]
      have h3v : loc2 3 = some (.int IntTy.u64 5) := by
        simp [loc2, loc1, Locals.upd]
      have hset5 : ExS Gen.prog ⟨loc2, m, false⟩
          (.set 5 (.var 3)) .normal ⟨loc3, m, false⟩ :=
        ExS.set (v := .int IntTy.u64 5) (EvE.var h3v)
      have wrap : ∀ (sF : State) (out : Outcome),
          ExS Gen.prog ⟨loc4, m, false⟩ parseAfterLoop0 out sF →
          ExS Gen.prog ⟨loc, m, false⟩ parseDataUriBody out sF := by
        intro sF out hrest
        rw [parse_data_uri_body_cons]
        exact ExS.seq hhead
          (ExS.seq hset3 (ExS.seq hset4 (ExS.seq hset5 (ExS.seq hloop0 hrest))))
      by_cases hsemi_lt : semi < len
      · -- suffix after loop when semi < len
          obtain ⟨rel, hrel, hsemi_eq⟩ :
              ∃ rel, GlTF.B64.firstSemiFrom 0 (List.drop 5 d) = some rel ∧
                semi = 5 + rel := by
            cases hf : GlTF.B64.firstSemiFrom 0 (List.drop 5 d) with
            | none =>
              rw [hf] at hsemiSpec
              simp at hsemiSpec
              omega
            | some r =>
              exact ⟨r, rfl, by rw [hsemiSpec, hf]⟩
          have hmlenRaw_eq : semi - 5 = rel := by omega
          let mimeLen : Nat := min rel 63
          have hmimeLen_le_rel : mimeLen ≤ rel := Nat.min_le_left rel 63
          have hmimeLen_le63 : mimeLen ≤ 63 := by
            dsimp only [mimeLen]; exact Nat.min_le_right rel 63
          let p : Nat := semi + 1
          let ds : Nat := p + 7
          let mime : Block := List.take mimeLen (List.drop 5 d)
          let loc5 : Locals := loc4.upd 6 (.int IntTy.u64 (semi - 5))
          let loc6 : Locals := loc5.upd 6 (.int IntTy.u64 mimeLen)
          let loc7 : Locals := loc6.upd 7 (.int IntTy.u64 0)
          let locLoopF : Locals := loc7.upd 7 (.int IntTy.u64 mimeLen)
          let locP : Locals := locLoopF.upd 3 (.int IntTy.u64 p)
          let locDs : Locals := locP.upd 3 (.int IntTy.u64 ds)
          refine ⟨if (7 ≤ len - p ∧
              List.take 7 (List.drop p d) = GlTF.B64.base64Marker)
            then locDs else locP, ?_⟩
          apply wrap
          have hrelb := firstSemiFrom_some_bounds 0 (List.drop 5 d) rel hrel
          have hdrop5len : (List.drop 5 d).length = len - 5 := by
            rw [List.length_drop, hdlen]
          have h5mime : 5 + mimeLen ≤ len := by omega
          have hsemige5 : 5 ≤ semi := by omega
          -- semi >= end is false
          have hv5 : EvE Gen.prog ⟨loc4, m, false⟩ (.var 5) (.int IntTy.u64 semi) :=
            EvE.var (by simp [loc4, Locals.upd])
          have hv4 : EvE Gen.prog ⟨loc4, m, false⟩ (.var 4) (.int IntTy.u64 len) :=
            EvE.var (by simp [loc4, loc3, loc2, loc1, Locals.upd])
          have hv3 : EvE Gen.prog ⟨loc4, m, false⟩ (.var 3) (.int IntTy.u64 5) :=
            EvE.var (by simp [loc4, loc3, loc2, loc1, Locals.upd])
          have hcondGeF : EvE Gen.prog ⟨loc4, m, false⟩
              (.bin .ge (some IntTy.u64) (.var 5) (.var 4)) (boolVal false) := by
            refine EvE.bin hv5 hv4 ?_
            rw [evalBin_ge_u64 semi len (by omega) (by omega)]
            have hn : ¬ semi ≥ len := by omega
            simp [boolVal, decide_eq_false_iff_not.mpr hn]
          have hiteSemi : ExS Gen.prog ⟨loc4, m, false⟩
              (.ite (.bin .ge (some IntTy.u64) (.var 5) (.var 4)) parseRet0 .skip)
              .normal ⟨loc4, m, false⟩ :=
            ExS.ite (bc := false) hcondGeF (truthy_boolVal false) ExS.skip
          apply ExS.seq
          · exact hiteSemi
          -- set 6 = semi - 5
          have hsub6 : EvE Gen.prog ⟨loc4, m, false⟩
              (.bin .sub (some IntTy.u64) (.var 5) (.var 3))
              (.int IntTy.u64 (semi - 5)) := by
            refine EvE.bin hv5 hv3 ?_
            rw [evalBin_sub_u64 semi 5 (by omega) (by decide)]
            simp [hsemige5]
          let loc5 : Locals := loc4.upd 6 (.int IntTy.u64 (semi - 5))
          have hset6 : ExS Gen.prog ⟨loc4, m, false⟩
              (.set 6 (.bin .sub (some IntTy.u64) (.var 5) (.var 3))) .normal
              ⟨loc5, m, false⟩ :=
            ExS.set (v := .int IntTy.u64 (semi - 5)) hsub6
          apply ExS.seq
          · exact hset6
          -- clamp
          let mimeExpr : Expr := .cast IntTy.u64 (.const (.int IntTy.u32 64))
          let loc6 : Locals := loc5.upd 6 (.int IntTy.u64 mimeLen)
          have hiteClamp : ExS Gen.prog ⟨loc5, m, false⟩
              (.ite (.bin .ge (some IntTy.u64) (.var 6) mimeExpr)
                (.set 6 (.cast IntTy.u64 (.const (.int IntTy.u32 63)))) .skip)
              .normal ⟨loc6, m, false⟩ := by
            by_cases hclamp : semi - 5 ≥ 64
            · have hv6 : EvE Gen.prog ⟨loc5, m, false⟩ (.var 6)
                  (.int IntTy.u64 (semi - 5)) :=
                EvE.var (by simp [loc5, Locals.upd])
              have hc64 : EvE Gen.prog ⟨loc5, m, false⟩ mimeExpr
                  (.int IntTy.u64 64) :=
                EvE.cast (EvE.const _) (evalCast_u64_u32_lt 64 (by decide))
              have hcondC : EvE Gen.prog ⟨loc5, m, false⟩
                  (.bin .ge (some IntTy.u64) (.var 6) mimeExpr) (boolVal true) := by
                refine EvE.bin hv6 hc64 ?_
                rw [evalBin_ge_u64 (semi - 5) 64 (by omega) (by decide)]
                simp [boolVal, decide_eq_true_eq.mpr hclamp]
              have hmimeVal : mimeLen = 63 := by
                dsimp only [mimeLen]
                exact Nat.min_eq_right (by omega)
              have hset63 : ExS Gen.prog ⟨loc5, m, false⟩
                  (.set 6 (.cast IntTy.u64 (.const (.int IntTy.u32 63)))) .normal
                  ⟨loc5.upd 6 (.int IntTy.u64 63), m, false⟩ :=
                ExS.set (v := .int IntTy.u64 63)
                  (EvE.cast (EvE.const _) (evalCast_u64_u32_lt 63 (by decide)))
              have hsame : loc5.upd 6 (.int IntTy.u64 63) = loc6 := by
                simp [loc6, hmimeVal]
              rw [← hsame]
              exact ExS.ite (bc := true) hcondC (truthy_boolVal true) hset63
            · have hv6 : EvE Gen.prog ⟨loc5, m, false⟩ (.var 6)
                  (.int IntTy.u64 (semi - 5)) :=
                EvE.var (by simp [loc5, Locals.upd])
              have hc64 : EvE Gen.prog ⟨loc5, m, false⟩ mimeExpr
                  (.int IntTy.u64 64) :=
                EvE.cast (EvE.const _) (evalCast_u64_u32_lt 64 (by decide))
              have hcondC : EvE Gen.prog ⟨loc5, m, false⟩
                  (.bin .ge (some IntTy.u64) (.var 6) mimeExpr) (boolVal false) := by
                refine EvE.bin hv6 hc64 ?_
                rw [evalBin_ge_u64 (semi - 5) 64 (by omega) (by decide)]
                simp [boolVal, decide_eq_false_iff_not.mpr hclamp]
              have hmimeVal : mimeLen = semi - 5 := by
                dsimp only [mimeLen]
                rw [← hmlenRaw_eq]
                exact Nat.min_eq_left (by omega)
              have hsame : loc6 = loc5 := by
                have h6 : loc5 6 = some (.int IntTy.u64 (semi - 5)) := by
                  simp [loc5, Locals.upd]
                simp [loc6, hmimeVal]
                exact Locals.upd_of_eq loc5 6 _ h6
              rw [hsame]
              exact ExS.ite (bc := false) hcondC (truthy_boolVal false) ExS.skip
          apply ExS.seq
          · exact hiteClamp
          -- set 7 = 0
          let mime : Block := List.take mimeLen (List.drop 5 d)
          let loc7 : Locals := loc6.upd 7 (.int IntTy.u64 0)
          have hset7 : ExS Gen.prog ⟨loc6, m, false⟩
              (.set 7 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal
              ⟨loc7, m, false⟩ :=
            ExS.set (v := .int IntTy.u64 0)
              (EvE.cast (EvE.const _) evalCast_u64_i32_zero)
          have hmime : List.take mimeLen (List.drop (uo + 5) blk) = mime := by
            have hdp : List.drop (uo + 5) blk = List.drop 5 (List.drop uo blk) := by
              exact (List.drop_drop (i := 5) (j := uo) (l := blk)).symm
            rw [hdp]
            have hp := take_drop_take_prefix (List.drop uo blk) len 5 mimeLen (by omega)
            rw [← hp]
          have h0_7 : loc7 0 = some (.ptr ub uo) := by
            simp [loc7, loc6, loc5, loc4, loc3, loc2, loc1, Locals.upd, h0]
          have h2_7 : loc7 2 = some (.ptr rb roff) := by
            simp [loc7, loc6, loc5, loc4, loc3, loc2, loc1, Locals.upd, h2]
          have h3_7 : loc7 3 = some (.int IntTy.u64 5) := by
            simp [loc7, loc6, loc5, loc4, loc3, loc2, loc1, Locals.upd]
          have h6_7 : loc7 6 = some (.int IntTy.u64 mimeLen) := by
            simp [loc7, loc6, loc5, Locals.upd]
          have h7_7 : loc7 7 = some (.int IntTy.u64 0) := by
            simp [loc7, Locals.upd]
          obtain ⟨locLoop, hloop1, hlocLoop⟩ :=
            parseMimeLoop_exs loc7 m false ub uo rb roff 5 mimeLen 0 blk rblk mime
              h0_7 h2_7 h3_7 h6_7 h7_7 hm_u hm_r hdisj hmime
              (by omega) (by omega)
              (by omega) (by omega) (by omega) rfl
          let locLoopF : Locals := loc7.upd 7 (.int IntTy.u64 mimeLen)
          let memLoop : Mem := m.upd rb (splice rblk (roff + 16) mime)
          have hmupd : m.upd rb rblk = m := Mem.upd_same_val m rb rblk hm_r
          have hloop1' : ExS Gen.prog ⟨loc7, m, false⟩
              Gen.tg3__parse_data_uri_loop1 .normal
              ⟨locLoopF, memLoop, false⟩ := by
            rw [hlocLoop] at hloop1
            rw [List.take_zero, splice_nil, hmupd] at hloop1
            exact hloop1
          have hpair01 := ExS.seq hset7 hloop1'
          apply ExS.seq
          · exact hpair01
          -- store NUL at mime_type[mimeLen]
          let curblk : Block := splice rblk (roff + 16) mime
          let memNul : Mem := m.upd rb (splice rblk (roff + 16) (mime ++ [0]))
          have hmimelen : mime.length = mimeLen := by
            dsimp only [mime]
            rw [List.length_take, hdrop5len]
            exact Nat.min_eq_left (by omega)
          have hcurlen : curblk.length = rblk.length := by
            dsimp only [curblk]
            apply splice_length
            rw [hmimelen]
            omega
          have hmcur_r : memLoop rb = some curblk := by
            dsimp only [memLoop, curblk]
            exact Mem.upd_same _ _ _
          have h2_loop : locLoopF 2 = some (.ptr rb roff) := by
            simp [locLoopF, loc7, loc6, loc5, loc4, loc3, loc2, loc1, Locals.upd, h2]
          have h6_loop : locLoopF 6 = some (.int IntTy.u64 mimeLen) := by
            simp [locLoopF, loc7, loc6, loc5, Locals.upd]
          have hfieldNul : EvE Gen.prog ⟨locLoopF, memLoop, false⟩
              (.field (.var 2) 16) (.ptr rb (roff + 16)) := by
            refine EvE.field (EvE.var h2_loop) ?_
            simp [ptrAddN, hmcur_r, hcurlen, hrb]
            omega
          have hdstNul : EvE Gen.prog ⟨locLoopF, memLoop, false⟩
              (.index (.field (.var 2) 16) (.var 6) 1) (.ptr rb (roff + 16 + mimeLen)) := by
            refine EvE.index hfieldNul (EvE.var h6_loop) ?_
            simp [IntTy.u64, ptrAddN, hmcur_r, hcurlen, Nat.mul_one, hrb]
            omega
          have hvalNul : EvE Gen.prog ⟨locLoopF, memLoop, false⟩
              (.cast IntTy.i8 (.const (.int IntTy.i32 0))) (.int IntTy.i8 0) :=
            EvE.cast (EvE.const _) evalCast_i8_i32_zero
          have hstoreEqNul :
              C.store memLoop (.int IntTy.i8) (.ptr rb (roff + 16 + mimeLen))
                (.int IntTy.i8 0) =
              .ok (memLoop.upd rb
                (splice curblk (roff + 16 + mimeLen) [(0 : Nat).toUInt8])) :=
            store_i8_byte memLoop rb (roff + 16 + mimeLen) curblk hmcur_r 0
              (by omega) (by decide)
          have hstNulRaw := ExS.store hdstNul hvalNul rfl hstoreEqNul
          have hcombNul : memLoop.upd rb
              (splice curblk (roff + 16 + mimeLen) [(0 : Nat).toUInt8]) =
              memNul := by
            have h0u : ((0 : Nat).toUInt8) = (0 : UInt8) := by simp
            rw [h0u]
            dsimp only [memLoop, curblk, memNul]
            rw [Mem.upd_upd]
            rw [show roff + 16 + mimeLen = roff + 16 + mime.length by rw [hmimelen]]
            rw [splice_append rblk (roff + 16) mime [0] (by
              simp only [List.length_singleton]
              omega)]
          rw [hcombNul] at hstNulRaw
          apply ExS.seq
          · exact hstNulRaw
          -- set 3 = semi + 1 (p)
          let p : Nat := semi + 1
          let locP : Locals := locLoopF.upd 3 (.int IntTy.u64 p)
          have hv5P : EvE Gen.prog ⟨locLoopF, memNul, false⟩
              (.var 5) (.int IntTy.u64 semi) :=
            EvE.var (by simp [locLoopF, loc7, loc6, loc5, loc4, Locals.upd])
          have hc1 : EvE Gen.prog ⟨locLoopF, memNul, false⟩
              (.cast IntTy.u64 (.const (.int IntTy.u32 1))) (.int IntTy.u64 1) :=
            EvE.cast (EvE.const _) (evalCast_u64_u32_lt 1 (by decide))
          have haddP : EvE Gen.prog ⟨locLoopF, memNul, false⟩
              (.bin .add (some IntTy.u64) (.var 5)
                (.cast IntTy.u64 (.const (.int IntTy.u32 1))))
              (.int IntTy.u64 p) := by
            refine EvE.bin hv5P hc1 ?_
            rw [evalBin_add_u64_t3 semi 1 (by omega) (by decide)]
            dsimp only [p]
            rw [Nat.mod_eq_of_lt (by omega)]
          have hsetP : ExS Gen.prog ⟨locLoopF, memNul, false⟩
              (.set 3 (.bin .add (some IntTy.u64) (.var 5)
                (.cast IntTy.u64 (.const (.int IntTy.u32 1))))) .normal
              ⟨locP, memNul, false⟩ :=
            ExS.set (v := .int IntTy.u64 p) haddP
          apply ExS.seq
          · exact hsetP
          -- common facts for the base64 check and outcome
          have hp_le_len : p ≤ len := by dsimp only [p]; omega
          have hp64 : p < 18446744073709551616 := by omega
          have hlen64' : len < 18446744073709551616 := by omega
          have hmemNul_ub : memNul ub = some blk := by
            dsimp only [memNul]
            rw [Mem.upd_ne _ _ hdisj]
            exact hm_u
          have hmemNul_lit : memNul 4096 = some Gen.literals := by
            dsimp only [memNul]
            rw [Mem.upd_ne _ _ (by intro h; exact hrlit h.symm)]
            exact hlit
          have h0P : locP 0 = some (.ptr ub uo) := by
            simp [locP, locLoopF, loc7, loc6, loc5, loc4, loc3, loc2, loc1, Locals.upd, h0]
          have h3P : locP 3 = some (.int IntTy.u64 p) := by
            simp [locP, Locals.upd]
          have h4P : locP 4 = some (.int IntTy.u64 len) := by
            simp [locP, locLoopF, loc7, loc6, loc5, loc4, loc3, loc2, loc1, Locals.upd]
          have take_drop_block : p + 7 ≤ len →
              List.take 7 (List.drop (uo + p) blk) =
              List.take 7 (List.drop p d) := by
            intro hp7
            have hdp : List.drop (uo + p) blk = List.drop p (List.drop uo blk) :=
              (List.drop_drop (i := p) (j := uo) (l := blk)).symm
            rw [hdp]
            have hpref := take_drop_take_prefix (List.drop uo blk) len p 7 hp7
            rw [← hpref]
          have hp_spec : 5 + rel + 1 = p := by dsimp only [p]; omega
          have hstep0 := parseDataUri_step d len hdlen hlen5 hprefok hrel
          dsimp only at hstep0
          rw [hp_spec] at hstep0
          by_cases hb64 : 7 ≤ len - p ∧
              List.take 7 (List.drop p d) = GlTF.B64.base64Marker
          · -- base64 marker matches: set data_start/data_len and return 1
            rw [if_pos hb64]
            have hp7 : p + 7 ≤ len := by omega
            have hmark : List.take 7 (List.drop (uo + p) blk) =
                GlTF.B64.base64Marker := by
              rw [take_drop_block hp7]
              exact hb64.2
            have hcondB64 := parseBase64Cond_false locP memNul false ub uo p len blk
              h0P h3P h4P hmemNul_ub hmemNul_lit hp64 hlen64' hp_le_len hub hp7 hmark
            have hiteSkip : ExS Gen.prog ⟨locP, memNul, false⟩
                (.ite parseBase64Cond parseRet0 .skip) .normal
                ⟨locP, memNul, false⟩ :=
              ExS.ite (bc := false) hcondB64 (truthy_boolVal false) ExS.skip
            apply ExS.seq
            · exact hiteSkip
            let ds : Nat := p + 7
            let locDs : Locals := locP.upd 3 (.int IntTy.u64 ds)
            have hcastP : EvE Gen.prog ⟨locP, memNul, false⟩
                (.cast IntTy.u64 (.var 3)) (.int IntTy.u64 p) :=
              EvE.cast (EvE.var h3P) (evalCast_u64_u64_lt p hp64)
            have hc7inner : EvE Gen.prog ⟨locP, memNul, false⟩
                (.cast IntTy.u64 (.const (.int IntTy.u32 7))) (.int IntTy.u64 7) :=
              EvE.cast (EvE.const _) (evalCast_u64_u32_lt 7 (by decide))
            have hc7outer : EvE Gen.prog ⟨locP, memNul, false⟩
                (.cast IntTy.u64 (.cast IntTy.u64 (.const (.int IntTy.u32 7))))
                (.int IntTy.u64 7) :=
              EvE.cast hc7inner (evalCast_u64_u64_lt 7 (by decide))
            have haddDs0 : EvE Gen.prog ⟨locP, memNul, false⟩
                (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var 3))
                  (.cast IntTy.u64 (.cast IntTy.u64 (.const (.int IntTy.u32 7)))))
                (.int IntTy.u64 (p + 7)) := by
              refine EvE.bin hcastP hc7outer ?_
              rw [evalBin_add_u64_t3 p 7 hp64 (by decide)]
              rw [Nat.mod_eq_of_lt (by omega)]
            have haddDs : EvE Gen.prog ⟨locP, memNul, false⟩
                (.cast IntTy.u64 (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var 3))
                  (.cast IntTy.u64 (.cast IntTy.u64 (.const (.int IntTy.u32 7))))))
                (.int IntTy.u64 ds) := by
              dsimp only [ds]
              exact EvE.cast haddDs0 (evalCast_u64_u64_lt (p + 7) (by omega))
            have hsetDs : ExS Gen.prog ⟨locP, memNul, false⟩
                (.set 3 (.cast IntTy.u64 (.bin .add (some IntTy.u64)
                  (.cast IntTy.u64 (.var 3))
                  (.cast IntTy.u64 (.cast IntTy.u64 (.const (.int IntTy.u32 7)))))))
                .normal ⟨locDs, memNul, false⟩ :=
              ExS.set (v := .int IntTy.u64 ds) haddDs
            apply ExS.seq
            · exact hsetDs
            -- store data_start pointer
            let blkNul : Block := splice rblk (roff + 16) (mime ++ [0])
            let encPtr : Block := encodeLE 8 (ptrPack (.ptr ub (uo + ds)))
            let encLen : Block := encodeLE 8 (len - ds)
            let blkPtr : Block := splice blkNul roff encPtr
            let memPtr : Mem := memNul.upd rb blkPtr
            let memLen : Mem := memPtr.upd rb (splice blkPtr (roff + 8) encLen)
            have h0Ds : locDs 0 = some (.ptr ub uo) := by
              simp [locDs, locP, locLoopF, loc7, loc6, loc5, loc4, loc3, loc2, loc1,
                Locals.upd, h0]
            have h2Ds : locDs 2 = some (.ptr rb roff) := by
              simp [locDs, locP, locLoopF, loc7, loc6, loc5, loc4, loc3, loc2, loc1,
                Locals.upd, h2]
            have h3Ds : locDs 3 = some (.int IntTy.u64 ds) := by
              simp [locDs, Locals.upd]
            have h4Ds : locDs 4 = some (.int IntTy.u64 len) := by
              simp [locDs, locP, locLoopF, loc7, loc6, loc5, loc4, loc3, loc2, loc1,
                Locals.upd]
            have hds_le_len : ds ≤ len := by dsimp only [ds]; omega
            have hblkNul_len : blkNul.length = rblk.length := by
              dsimp only [blkNul]
              apply splice_length
              simp only [List.length_append, List.length_singleton]
              rw [hmimelen]
              omega
            have hencPtr_len : encPtr.length = 8 := by
              dsimp only [encPtr]
              rw [encodeLE_length]
            have hemcurNul : memNul rb = some blkNul := by
              dsimp only [memNul, blkNul]
              exact Mem.upd_same _ _ _
            have hfield0 : EvE Gen.prog ⟨locDs, memNul, false⟩
                (.field (.var 2) 0) (.ptr rb roff) := by
              refine EvE.field (EvE.var h2Ds) ?_
              simp [ptrAddN, hemcurNul, hblkNul_len]
              omega
            have hvalPtr : EvE Gen.prog ⟨locDs, memNul, false⟩
                (.index (.var 0) (.var 3) 1) (.ptr ub (uo + ds)) :=
              evIndexCharPtr locDs memNul false ub uo ds (.var 3) blk h0Ds
                (EvE.var h3Ds) hmemNul_ub (by omega)
            have hstoreEqPtr :
                C.store memNul .ptr (.ptr rb roff) (.ptr ub (uo + ds)) =
                .ok memPtr := by
              have h := store_ptr_val memNul rb roff blkNul hemcurNul ub (uo + ds)
                (by rw [hblkNul_len]; omega)
              simpa [memPtr, blkPtr, encPtr] using h
            have hstPtr : ExS Gen.prog ⟨locDs, memNul, false⟩
                (.store .ptr (.field (.var 2) 0) (.index (.var 0) (.var 3) 1))
                .normal ⟨locDs, memPtr, false⟩ :=
              ExS.store hfield0 hvalPtr rfl hstoreEqPtr
            apply ExS.seq
            · exact hstPtr
            -- store data_len
            have hemPtr : memPtr rb = some blkPtr := by
              dsimp only [memPtr]
              exact Mem.upd_same _ _ _
            have hblkPtr_len : blkPtr.length = rblk.length := by
              dsimp only [blkPtr]
              rw [splice_length blkNul roff encPtr (by rw [hencPtr_len, hblkNul_len]; omega)]
              exact hblkNul_len
            have hfield8 : EvE Gen.prog ⟨locDs, memPtr, false⟩
                (.field (.var 2) 8) (.ptr rb (roff + 8)) := by
              refine EvE.field (EvE.var h2Ds) ?_
              simp [ptrAddN, hemPtr, hblkPtr_len]
              omega
            have hvalLen : EvE Gen.prog ⟨locDs, memPtr, false⟩
                (.bin .sub (some IntTy.u64) (.var 4) (.var 3))
                (.int IntTy.u64 (len - ds)) := by
              refine EvE.bin (EvE.var h4Ds) (EvE.var h3Ds) ?_
              rw [evalBin_sub_u64 len ds hlen64' (by omega)]
              simp [hds_le_len]
            have hstoreEqLen :
                C.store memPtr (.int IntTy.u64) (.ptr rb (roff + 8))
                  (.int IntTy.u64 (len - ds)) = .ok memLen := by
              have hbytes : IntTy.u64.bytes = 8 := rfl
              have hb : roff + 8 + IntTy.u64.bytes ≤ blkPtr.length := by
                rw [hbytes, hblkPtr_len]
                omega
              have h := store_int memPtr rb (roff + 8) blkPtr hemPtr IntTy.u64
                (len - ds) hb
              rw [hbytes] at h
              simpa [memLen, encLen] using h
            have hstLen : ExS Gen.prog ⟨locDs, memPtr, false⟩
                (.store (.int IntTy.u64) (.field (.var 2) 8)
                  (.bin .sub (some IntTy.u64) (.var 4) (.var 3)))
                .normal ⟨locDs, memLen, false⟩ :=
              ExS.store hfield8 hvalLen rfl hstoreEqLen
            apply ExS.seq
            · exact hstLen
            -- return 1
            have hout : GlTF.B64.parseDataUri d len = .ok mime ds (len - ds) := by
              have hs := hstep0
              rw [if_pos hb64] at hs
              simpa [ds] using hs
            rw [hout]
            have hmemE : m.upd rb (parseResultBlock rblk roff ub uo
                (.ok mime ds (len - ds))) = memLen := by
              dsimp only [parseResultBlock, memLen, memPtr, memNul, blkPtr, blkNul,
                encPtr, encLen]
              simp only [Mem.upd_upd]
            rw [hmemE]
            simp only [GlTF.B64.DataUriOutcome.code]
            refine ExS.ret (s := ⟨locDs, memLen, false⟩)
              (e := .const (.int IntTy.i32 1)) (v := .int IntTy.i32 1) ?_
            exact EvE.const _
          · -- marker absent / too short: failBase64 (mime already written)
            rw [if_neg hb64]
            have hcondB64 : EvE Gen.prog ⟨locP, memNul, false⟩
                parseBase64Cond (boolVal true) := by
              by_cases hshort : len - p < 7
              · exact parseBase64Cond_short locP memNul false uo p len h3P h4P
                  hp64 hlen64' hp_le_len hshort
              · have hp7 : p + 7 ≤ len := by omega
                have hmarkne_d : List.take 7 (List.drop p d) ≠
                    GlTF.B64.base64Marker := by
                  intro hm; apply hb64; exact ⟨by omega, hm⟩
                have hmarkne : List.take 7 (List.drop (uo + p) blk) ≠
                    GlTF.B64.base64Marker := by
                  intro h; apply hmarkne_d
                  rw [← take_drop_block hp7]
                  exact h
                exact parseBase64Cond_mismatch locP memNul false ub uo p len blk
                  h0P h3P h4P hmemNul_ub hmemNul_lit hp64 hlen64' hp_le_len hub hp7 hmarkne
            have hiteRet : ExS Gen.prog ⟨locP, memNul, false⟩
                (.ite parseBase64Cond parseRet0 .skip)
                (.ret (some (.int IntTy.i32 0))) ⟨locP, memNul, false⟩ :=
              ExS.ite (bc := true) hcondB64 (truthy_boolVal true) (ExS.ret (EvE.const _))
            have hout : GlTF.B64.parseDataUri d len = .failBase64 mime := by
              have hs := hstep0
              rw [if_neg hb64] at hs
              simpa [mime, mimeLen] using hs
            rw [hout]
            have hmemE : m.upd rb (parseResultBlock rblk roff ub uo
                (.failBase64 mime)) = memNul := by
              dsimp only [parseResultBlock, memNul]
            rw [hmemE]
            apply ExS.seq_ret
            exact hiteRet
      · -- semi >= len: failNoSemi
        refine ⟨loc4, ?_⟩
        apply wrap
        have hfs : GlTF.B64.firstSemiFrom 0 (List.drop 5 d) = none := by
          cases hf : GlTF.B64.firstSemiFrom 0 (List.drop 5 d) with
          | none => rfl
          | some rel =>
            have hs : semi = 5 + rel := by
              simp [hsemiSpec, hf]
            have hb := firstSemiFrom_some_bounds 0 (List.drop 5 d) rel hf
            have hlen5d : (List.drop 5 d).length = len - 5 := by
              rw [List.length_drop, hdlen]
            omega
        have hsemi_len : semi = len := by
          rw [hsemiSpec, hfs]
        have hge : semi ≥ len := by omega
        have hv5 : EvE Gen.prog ⟨loc4, m, false⟩ (.var 5) (.int IntTy.u64 semi) :=
          EvE.var (by simp [loc4, Locals.upd])
        have hv4 : EvE Gen.prog ⟨loc4, m, false⟩ (.var 4) (.int IntTy.u64 len) :=
          EvE.var (by simp [loc4, loc3, loc2, loc1, Locals.upd])
        have hcondGe : EvE Gen.prog ⟨loc4, m, false⟩
            (.bin .ge (some IntTy.u64) (.var 5) (.var 4)) (boolVal true) := by
          refine EvE.bin hv5 hv4 ?_
          rw [evalBin_ge_u64 semi len (by omega) (by omega)]
          simp [boolVal, decide_eq_true_eq.mpr hge]
        have hiteRet : ExS Gen.prog ⟨loc4, m, false⟩
            (.ite (.bin .ge (some IntTy.u64) (.var 5) (.var 4)) parseRet0 .skip)
            (.ret (some (.int IntTy.i32 0))) ⟨loc4, m, false⟩ :=
          ExS.ite (bc := true) hcondGe (truthy_boolVal true) (ExS.ret (EvE.const _))
        have hout : GlTF.B64.parseDataUri d len = .failNoSemi :=
          parseDataUri_eq_failNoSemi d len hdlen hlen5 hprefok hfs
        have hcode : (GlTF.B64.parseDataUri d len).code = 0 := by rw [hout]; rfl
        have hblock : parseResultBlock rblk roff ub uo (GlTF.B64.parseDataUri d len) =
            rblk := by rw [hout]; rfl
        rw [hcode, hblock, Mem.upd_same_val m rb rblk hm_r]
        apply ExS.seq_ret
        exact hiteRet

    · -- len >= 5 but prefix mismatch: failStart
      have hprefne : List.take 5 (List.take len (List.drop uo blk)) ≠
          GlTF.B64.dataUriPrefix := by
        intro h; apply hprefok
        simpa [d] using h
      have hcond := parseHeadCond_true_prefix loc m false ub uo len blk h0 h1 hm_u hlit
        hlen32 hub hlen5 hprefne
      have hout : GlTF.B64.parseDataUri d len = .failStart :=
        parseDataUri_eq_failStart d len hdlen (by
          intro hc; exact hprefok hc.2)
      have hcode : (GlTF.B64.parseDataUri d len).code = 0 := by rw [hout]; rfl
      have hblock : parseResultBlock rblk roff ub uo (GlTF.B64.parseDataUri d len) =
          rblk := by rw [hout]; rfl
      rw [hcode, hblock, Mem.upd_same_val m rb rblk hm_r]
      refine ⟨loc, ?_⟩
      apply ExS.seq_ret
      exact ExS.ite (bc := true) hcond (truthy_boolVal true) (ExS.ret (EvE.const _))

  · -- len < 5: failStart
    have hcond := parseHeadCond_true_short' loc m false ub uo len h0 h1 hlen32
      (by omega)
    have hout : GlTF.B64.parseDataUri d len = .failStart :=
      parseDataUri_eq_failStart d len hdlen (by
        intro hc; omega)
    have hcode : (GlTF.B64.parseDataUri d len).code = 0 := by rw [hout]; rfl
    have hblock : parseResultBlock rblk roff ub uo (GlTF.B64.parseDataUri d len) =
        rblk := by rw [hout]; rfl
    rw [hcode, hblock, Mem.upd_same_val m rb rblk hm_r]
    refine ⟨loc, ?_⟩
    apply ExS.seq_ret
    exact ExS.ite (bc := true) hcond (truthy_boolVal true) (ExS.ret (EvE.const _))

end GlTF.C.Proofs
