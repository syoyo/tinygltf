/-
  T3 helper refinements: component/num components, base64 helpers.
-/
import GlTF.C.Proofs.Layout
import GlTF.Model
import GlTF.B64

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Glb

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000

theorem evalBin_eq_i32 (a c : Nat) (ha : a < 4294967296) (hc : c < 2147483648) :
    evalBin .eq (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 c)
      = .ok (boolVal (a = c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, IntTy.modulus,
    Nat.mod_eq_of_lt ha, boolVal]
  by_cases ha31 : 2147483648 ≤ a
  · have hc31 : ¬ 2147483648 ≤ c := by omega
    have hne : a ≠ c := by omega
    have hne' : (a : Int) - 4294967296 ≠ (c : Int) := by omega
    simp [ha31, hc31, hne, hne']
  · have hc31 : ¬ 2147483648 ≤ c := by omega
    by_cases h : a = c
    · subst h; simp
    · have h' : (a : Int) ≠ (c : Int) := by omega
      simp [ha31, hc31, h, h']

theorem evMulU64 (loc : Locals) (m : Mem) (ro : Bool) (a b : Nat) (aE bE : Expr)
    (ha : EvE Gen.prog ⟨loc, m, ro⟩ aE (.int IntTy.u64 a))
    (hb : EvE Gen.prog ⟨loc, m, ro⟩ bE (.int IntTy.u64 b))
    (h : a * b < 18446744073709551616) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.bin .mul (some IntTy.u64) aE bE) (.int IntTy.u64 (a * b)) := by
  refine EvE.bin ha hb ?_
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt h]

theorem evDivU64 (loc : Locals) (m : Mem) (ro : Bool) (a b : Nat) (aE bE : Expr)
    (ha : EvE Gen.prog ⟨loc, m, ro⟩ aE (.int IntTy.u64 a))
    (hb : EvE Gen.prog ⟨loc, m, ro⟩ bE (.int IntTy.u64 b))
    (hb0 : b ≠ 0) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.bin .div (some IntTy.u64) aE bE) (.int IntTy.u64 (a / b)) := by
  refine EvE.bin ha hb ?_
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus, hb0]

theorem b64_decoded_len_correct (loc : Locals) (m : Mem) (n : Nat)
    (h0 : loc 0 = some (.int IntTy.u64 n))
    (hn3 : n * 3 < 18446744073709551616) :
    ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3__b64_decoded_len.body
      (.ret (some (.int IntTy.u64 (GlTF.B64.decodedLen n)))) ⟨loc, m, false⟩ := by
  have hmul : EvE Gen.prog ⟨loc, m, false⟩
      (.bin .mul (some IntTy.u64) (.var 0) (Expr.cast IntTy.u64 (Expr.const (Val.int IntTy.u32 3))))
      (.int IntTy.u64 (n * 3)) :=
    evMulU64 loc m false n 3 (.var 0)
      (Expr.cast IntTy.u64 (Expr.const (Val.int IntTy.u32 3))) (EvE.var h0)
      (evCastU64U32 loc m false 3 (by decide)) hn3
  have hdiv : EvE Gen.prog ⟨loc, m, false⟩
      (.bin .div (some IntTy.u64)
        (.bin .mul (some IntTy.u64) (.var 0) (Expr.cast IntTy.u64 (Expr.const (Val.int IntTy.u32 3))))
        (Expr.cast IntTy.u64 (Expr.const (Val.int IntTy.u32 4))))
      (.int IntTy.u64 (n * 3 / 4)) :=
    evDivU64 loc m false (n * 3) 4
      (.bin .mul (some IntTy.u64) (.var 0) (Expr.cast IntTy.u64 (Expr.const (Val.int IntTy.u32 3))))
      (Expr.cast IntTy.u64 (Expr.const (Val.int IntTy.u32 4))) hmul
      (evCastU64U32 loc m false 4 (by decide)) (by decide)
  have hmod : n * 3 % 18446744073709551616 = n * 3 := Nat.mod_eq_of_lt hn3
  simp only [Gen.tg3__b64_decoded_len, GlTF.B64.decodedLen, hmod]
  exact ExS.ret hdiv

theorem int32_ofNat_ne (n c : Nat) (hn : n < 4294967296) (hc : c < 2147483648)
    (h : n ≠ c) : (Int32.ofNat n) ≠ (Int32.ofNat c) := by
  intro he
  have hb := congrArg (fun x : Int32 => x.toBitVec.toNat) he
  simp [Int32.ofNat, Int32.toBitVec, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : c < 4294967296)] at hb
  exact h hb


theorem evNegOneI32 (loc : Locals) (m : Mem) (ro : Bool) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.un .neg IntTy.i32 (.const (.int IntTy.i32 1)))
      (.int IntTy.i32 4294967295) := by
  refine EvE.un (EvE.const _) ?_
  rfl

theorem component_size_correct (loc : Locals) (m : Mem) (ro : Bool) (n : Nat)
    (h0 : loc 0 = some (.int IntTy.i32 n)) (hn : n < 4294967296) :
    ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3_component_size.body
      (.ret (some (.int IntTy.i32 (GlTF.wrap32 (GlTF.componentSize (Int32.ofNat n))))))
      ⟨loc, m, ro⟩ := by
  have evEq (c : Nat) (hc : c < 2147483648) :
      EvE Gen.prog ⟨loc, m, ro⟩
        (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 c)))
        (boolVal (n = c)) :=
    EvE.bin (EvE.var h0) (EvE.const _) (evalBin_eq_i32 n c hn hc)
  have spec1 (h : n = 5120 ∨ n = 5121) :
      GlTF.wrap32 (GlTF.componentSize (Int32.ofNat n)) = 1 := by
    rcases h with rfl | rfl <;> decide
  have spec2 (h : n = 5122 ∨ n = 5123) :
      GlTF.wrap32 (GlTF.componentSize (Int32.ofNat n)) = 2 := by
    rcases h with rfl | rfl <;> decide
  have spec4 (h : n = 5124 ∨ n = 5125 ∨ n = 5126) :
      GlTF.wrap32 (GlTF.componentSize (Int32.ofNat n)) = 4 := by
    rcases h with rfl | rfl | rfl <;> decide
  have spec8 (h : n = 5130) : GlTF.wrap32 (GlTF.componentSize (Int32.ofNat n)) = 8 := by
    subst h; decide
  have specM (h1 : n ≠ 5120) (h2 : n ≠ 5121) (h3 : n ≠ 5122) (h4 : n ≠ 5123)
      (h5 : n ≠ 5124) (h6 : n ≠ 5125) (h7 : n ≠ 5126) (h8 : n ≠ 5130) :
      GlTF.wrap32 (GlTF.componentSize (Int32.ofNat n)) = 4294967295 := by
    have e1 : Int32.ofNat n ≠ (5120 : Int32) := by simpa using int32_ofNat_ne n 5120 hn (by decide) h1
    have e2 : Int32.ofNat n ≠ (5121 : Int32) := by simpa using int32_ofNat_ne n 5121 hn (by decide) h2
    have e3 : Int32.ofNat n ≠ (5122 : Int32) := by simpa using int32_ofNat_ne n 5122 hn (by decide) h3
    have e4 : Int32.ofNat n ≠ (5123 : Int32) := by simpa using int32_ofNat_ne n 5123 hn (by decide) h4
    have e5 : Int32.ofNat n ≠ (5124 : Int32) := by simpa using int32_ofNat_ne n 5124 hn (by decide) h5
    have e6 : Int32.ofNat n ≠ (5125 : Int32) := by simpa using int32_ofNat_ne n 5125 hn (by decide) h6
    have e7 : Int32.ofNat n ≠ (5126 : Int32) := by simpa using int32_ofNat_ne n 5126 hn (by decide) h7
    have e8 : Int32.ofNat n ≠ (5130 : Int32) := by simpa using int32_ofNat_ne n 5130 hn (by decide) h8
    simp [GlTF.componentSize, GlTF.CT.byte, GlTF.CT.ubyte, GlTF.CT.short, GlTF.CT.ushort,
      GlTF.CT.int, GlTF.CT.uint, GlTF.CT.float, GlTF.CT.double, e1, e2, e3, e4, e5, e6, e7, e8,
      GlTF.wrap32]
  simp only [Gen.tg3_component_size]
  by_cases h1 : n = 5120
  · have hc : EvE Gen.prog ⟨loc, m, ro⟩
        (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 5120)))
        (boolVal true) := by simpa [h1] using evEq 5120 (by decide)
    rw [spec1 (Or.inl h1)]
    exact ExS.ite (bc := true) hc (by simp [truthy, boolVal]) (ExS.ret (EvE.const _))
  · have hc : EvE Gen.prog ⟨loc, m, ro⟩
        (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 5120)))
        (boolVal false) := by simpa [h1] using evEq 5120 (by decide)
    apply ExS.ite (bc := false) hc (by simp [truthy, boolVal])
    by_cases h2 : n = 5121
    · have hc2 : EvE Gen.prog ⟨loc, m, ro⟩
          (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 5121)))
          (boolVal true) := by simpa [h2] using evEq 5121 (by decide)
      rw [spec1 (Or.inr h2)]
      exact ExS.ite (bc := true) hc2 (by simp [truthy, boolVal]) (ExS.ret (EvE.const _))
    · have hc2 : EvE Gen.prog ⟨loc, m, ro⟩
          (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 5121)))
          (boolVal false) := by simpa [h2] using evEq 5121 (by decide)
      apply ExS.ite (bc := false) hc2 (by simp [truthy, boolVal])
      by_cases h3 : n = 5122
      · have hc3 : EvE Gen.prog ⟨loc, m, ro⟩
            (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 5122)))
            (boolVal true) := by simpa [h3] using evEq 5122 (by decide)
        rw [spec2 (Or.inl h3)]
        exact ExS.ite (bc := true) hc3 (by simp [truthy, boolVal]) (ExS.ret (EvE.const _))
      · have hc3 : EvE Gen.prog ⟨loc, m, ro⟩
            (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 5122)))
            (boolVal false) := by simpa [h3] using evEq 5122 (by decide)
        apply ExS.ite (bc := false) hc3 (by simp [truthy, boolVal])
        by_cases h4 : n = 5123
        · have hc4 : EvE Gen.prog ⟨loc, m, ro⟩
              (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 5123)))
              (boolVal true) := by simpa [h4] using evEq 5123 (by decide)
          rw [spec2 (Or.inr h4)]
          exact ExS.ite (bc := true) hc4 (by simp [truthy, boolVal]) (ExS.ret (EvE.const _))
        · have hc4 : EvE Gen.prog ⟨loc, m, ro⟩
              (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 5123)))
              (boolVal false) := by simpa [h4] using evEq 5123 (by decide)
          apply ExS.ite (bc := false) hc4 (by simp [truthy, boolVal])
          by_cases h5 : n = 5124
          · have hc5 : EvE Gen.prog ⟨loc, m, ro⟩
                (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 5124)))
                (boolVal true) := by simpa [h5] using evEq 5124 (by decide)
            rw [spec4 (Or.inl h5)]
            exact ExS.ite (bc := true) hc5 (by simp [truthy, boolVal]) (ExS.ret (EvE.const _))
          · have hc5 : EvE Gen.prog ⟨loc, m, ro⟩
                (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 5124)))
                (boolVal false) := by simpa [h5] using evEq 5124 (by decide)
            apply ExS.ite (bc := false) hc5 (by simp [truthy, boolVal])
            by_cases h6 : n = 5125
            · have hc6 : EvE Gen.prog ⟨loc, m, ro⟩
                  (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 5125)))
                  (boolVal true) := by simpa [h6] using evEq 5125 (by decide)
              rw [spec4 (Or.inr (Or.inl h6))]
              exact ExS.ite (bc := true) hc6 (by simp [truthy, boolVal]) (ExS.ret (EvE.const _))
            · have hc6 : EvE Gen.prog ⟨loc, m, ro⟩
                  (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 5125)))
                  (boolVal false) := by simpa [h6] using evEq 5125 (by decide)
              apply ExS.ite (bc := false) hc6 (by simp [truthy, boolVal])
              by_cases h7 : n = 5126
              · have hc7 : EvE Gen.prog ⟨loc, m, ro⟩
                    (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 5126)))
                    (boolVal true) := by simpa [h7] using evEq 5126 (by decide)
                rw [spec4 (Or.inr (Or.inr h7))]
                exact ExS.ite (bc := true) hc7 (by simp [truthy, boolVal]) (ExS.ret (EvE.const _))
              · have hc7 : EvE Gen.prog ⟨loc, m, ro⟩
                    (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 5126)))
                    (boolVal false) := by simpa [h7] using evEq 5126 (by decide)
                apply ExS.ite (bc := false) hc7 (by simp [truthy, boolVal])
                by_cases h8 : n = 5130
                · have hc8 : EvE Gen.prog ⟨loc, m, ro⟩
                      (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 5130)))
                      (boolVal true) := by simpa [h8] using evEq 5130 (by decide)
                  rw [spec8 h8]
                  exact ExS.ite (bc := true) hc8 (by simp [truthy, boolVal]) (ExS.ret (EvE.const _))
                · have hc8 : EvE Gen.prog ⟨loc, m, ro⟩
                      (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 5130)))
                      (boolVal false) := by simpa [h8] using evEq 5130 (by decide)
                  rw [specM h1 h2 h3 h4 h5 h6 h7 h8]
                  apply ExS.ite (bc := false) hc8 (by simp [truthy, boolVal])
                  exact ExS.ret (evNegOneI32 loc m ro)

theorem num_components_correct (loc : Locals) (m : Mem) (ro : Bool) (n : Nat)
    (h0 : loc 0 = some (.int IntTy.i32 n)) (hn : n < 4294967296) :
    ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3_num_components.body
      (.ret (some (.int IntTy.i32 (GlTF.wrap32 (GlTF.numComponents (Int32.ofNat n))))))
      ⟨loc, m, ro⟩ := by
  have evEq (c : Nat) (hc : c < 2147483648) :
      EvE Gen.prog ⟨loc, m, ro⟩
        (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 c)))
        (boolVal (n = c)) :=
    EvE.bin (EvE.var h0) (EvE.const _) (evalBin_eq_i32 n c hn hc)
  have spec1 (h : n = 65) : GlTF.wrap32 (GlTF.numComponents (Int32.ofNat n)) = 1 := by
    subst h; decide
  have spec2 (h : n = 2) : GlTF.wrap32 (GlTF.numComponents (Int32.ofNat n)) = 2 := by
    subst h; decide
  have spec3 (h : n = 3) : GlTF.wrap32 (GlTF.numComponents (Int32.ofNat n)) = 3 := by
    subst h; decide
  have spec4a (h : n = 4) : GlTF.wrap32 (GlTF.numComponents (Int32.ofNat n)) = 4 := by
    subst h; decide
  have spec4b (h : n = 34) : GlTF.wrap32 (GlTF.numComponents (Int32.ofNat n)) = 4 := by
    subst h; decide
  have spec9 (h : n = 35) : GlTF.wrap32 (GlTF.numComponents (Int32.ofNat n)) = 9 := by
    subst h; decide
  have spec16 (h : n = 36) : GlTF.wrap32 (GlTF.numComponents (Int32.ofNat n)) = 16 := by
    subst h; decide
  have specM (h1 : n ≠ 65) (h2 : n ≠ 2) (h3 : n ≠ 3) (h4 : n ≠ 4)
      (h5 : n ≠ 34) (h6 : n ≠ 35) (h7 : n ≠ 36) :
      GlTF.wrap32 (GlTF.numComponents (Int32.ofNat n)) = 4294967295 := by
    have e1 : Int32.ofNat n ≠ (65 : Int32) := by simpa using int32_ofNat_ne n 65 hn (by decide) h1
    have e2 : Int32.ofNat n ≠ (2 : Int32) := by simpa using int32_ofNat_ne n 2 hn (by decide) h2
    have e3 : Int32.ofNat n ≠ (3 : Int32) := by simpa using int32_ofNat_ne n 3 hn (by decide) h3
    have e4 : Int32.ofNat n ≠ (4 : Int32) := by simpa using int32_ofNat_ne n 4 hn (by decide) h4
    have e5 : Int32.ofNat n ≠ (34 : Int32) := by simpa using int32_ofNat_ne n 34 hn (by decide) h5
    have e6 : Int32.ofNat n ≠ (35 : Int32) := by simpa using int32_ofNat_ne n 35 hn (by decide) h6
    have e7 : Int32.ofNat n ≠ (36 : Int32) := by simpa using int32_ofNat_ne n 36 hn (by decide) h7
    simp [GlTF.numComponents, GlTF.AT.scalar, GlTF.AT.vec2, GlTF.AT.vec3, GlTF.AT.vec4,
      GlTF.AT.mat2, GlTF.AT.mat3, GlTF.AT.mat4, e1, e2, e3, e4, e5, e6, e7, GlTF.wrap32]
  simp only [Gen.tg3_num_components]
  by_cases h1 : n = 65
  · have hc : EvE Gen.prog ⟨loc, m, ro⟩
        (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 65)))
        (boolVal true) := by simpa [h1] using evEq 65 (by decide)
    rw [spec1 h1]
    exact ExS.ite (bc := true) hc (by simp [truthy, boolVal]) (ExS.ret (EvE.const _))
  · have hc : EvE Gen.prog ⟨loc, m, ro⟩
        (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 65)))
        (boolVal false) := by simpa [h1] using evEq 65 (by decide)
    apply ExS.ite (bc := false) hc (by simp [truthy, boolVal])
    by_cases h2 : n = 2
    · have hc2 : EvE Gen.prog ⟨loc, m, ro⟩
          (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 2)))
          (boolVal true) := by simpa [h2] using evEq 2 (by decide)
      rw [spec2 h2]
      exact ExS.ite (bc := true) hc2 (by simp [truthy, boolVal]) (ExS.ret (EvE.const _))
    · have hc2 : EvE Gen.prog ⟨loc, m, ro⟩
          (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 2)))
          (boolVal false) := by simpa [h2] using evEq 2 (by decide)
      apply ExS.ite (bc := false) hc2 (by simp [truthy, boolVal])
      by_cases h3 : n = 3
      · have hc3 : EvE Gen.prog ⟨loc, m, ro⟩
            (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 3)))
            (boolVal true) := by simpa [h3] using evEq 3 (by decide)
        rw [spec3 h3]
        exact ExS.ite (bc := true) hc3 (by simp [truthy, boolVal]) (ExS.ret (EvE.const _))
      · have hc3 : EvE Gen.prog ⟨loc, m, ro⟩
            (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 3)))
            (boolVal false) := by simpa [h3] using evEq 3 (by decide)
        apply ExS.ite (bc := false) hc3 (by simp [truthy, boolVal])
        by_cases h4 : n = 4
        · have hc4 : EvE Gen.prog ⟨loc, m, ro⟩
              (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 4)))
              (boolVal true) := by simpa [h4] using evEq 4 (by decide)
          rw [spec4a h4]
          exact ExS.ite (bc := true) hc4 (by simp [truthy, boolVal]) (ExS.ret (EvE.const _))
        · have hc4 : EvE Gen.prog ⟨loc, m, ro⟩
              (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 4)))
              (boolVal false) := by simpa [h4] using evEq 4 (by decide)
          apply ExS.ite (bc := false) hc4 (by simp [truthy, boolVal])
          by_cases h5 : n = 34
          · have hc5 : EvE Gen.prog ⟨loc, m, ro⟩
                (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 34)))
                (boolVal true) := by simpa [h5] using evEq 34 (by decide)
            rw [spec4b h5]
            exact ExS.ite (bc := true) hc5 (by simp [truthy, boolVal]) (ExS.ret (EvE.const _))
          · have hc5 : EvE Gen.prog ⟨loc, m, ro⟩
                (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 34)))
                (boolVal false) := by simpa [h5] using evEq 34 (by decide)
            apply ExS.ite (bc := false) hc5 (by simp [truthy, boolVal])
            by_cases h6 : n = 35
            · have hc6 : EvE Gen.prog ⟨loc, m, ro⟩
                  (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 35)))
                  (boolVal true) := by simpa [h6] using evEq 35 (by decide)
              rw [spec9 h6]
              exact ExS.ite (bc := true) hc6 (by simp [truthy, boolVal]) (ExS.ret (EvE.const _))
            · have hc6 : EvE Gen.prog ⟨loc, m, ro⟩
                  (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 35)))
                  (boolVal false) := by simpa [h6] using evEq 35 (by decide)
              apply ExS.ite (bc := false) hc6 (by simp [truthy, boolVal])
              by_cases h7 : n = 36
              · have hc7 : EvE Gen.prog ⟨loc, m, ro⟩
                    (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 36)))
                    (boolVal true) := by simpa [h7] using evEq 36 (by decide)
                rw [spec16 h7]
                exact ExS.ite (bc := true) hc7 (by simp [truthy, boolVal]) (ExS.ret (EvE.const _))
              · have hc7 : EvE Gen.prog ⟨loc, m, ro⟩
                    (Expr.bin .eq (some IntTy.i32) (.var 0) (Expr.const (Val.int IntTy.i32 36)))
                    (boolVal false) := by simpa [h7] using evEq 36 (by decide)
                rw [specM h1 h2 h3 h4 h5 h6 h7]
                apply ExS.ite (bc := false) hc7 (by simp [truthy, boolVal])
                exact ExS.ret (evNegOneI32 loc m ro)

theorem charValueU_ofNat (n : Nat) (hn : n < 256) :
    GlTF.B64.charValueU (UInt8.ofNat n) =
      (if 65 ≤ n ∧ n ≤ 90 then n - 65
       else if 97 ≤ n ∧ n ≤ 122 then n - 97 + 26
       else if 48 ≤ n ∧ n ≤ 57 then n - 48 + 52
       else if n = 43 then 62
       else if n = 47 then 63
       else 4294967295) := by
  simp [GlTF.B64.charValueU, UInt8.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem evCastU8I32 (loc : Locals) (m : Mem) (ro : Bool) (n : Nat) (hn : n < 256)
    (h0 : loc 0 = some (.int IntTy.u8 n)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.cast IntTy.i32 (.var 0)) (.int IntTy.i32 n) := by
  refine EvE.cast (EvE.var h0) ?_
  simp [evalCast, IntTy.u8, IntTy.i32, IntTy.modulus, Nat.mod_eq_of_lt (by omega : n < 4294967296)]

theorem evalBin_ge_i32 (a c : Nat) (ha : a < 2147483648) (hc : c < 2147483648) :
    evalBin .ge (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 c)
      = .ok (boolVal (a ≥ c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, IntTy.modulus,
    Nat.mod_eq_of_lt (by omega : a < 4294967296), Nat.mod_eq_of_lt (by omega : c < 4294967296),
    boolVal]
  by_cases h : c ≤ a
  · have ha' : ¬ 2147483648 ≤ a := by omega
    have hc' : ¬ 2147483648 ≤ c := by omega
    simp [h, ha', hc']
  · have h' : ¬ (a ≥ c) := by omega
    have ha' : ¬ 2147483648 ≤ a := by omega
    have hc' : ¬ 2147483648 ≤ c := by omega
    simp [h', h, ha', hc']

theorem evalBin_le_i32 (a c : Nat) (ha : a < 2147483648) (hc : c < 2147483648) :
    evalBin .le (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 c)
      = .ok (boolVal (a ≤ c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, IntTy.modulus,
    Nat.mod_eq_of_lt (by omega : a < 4294967296), Nat.mod_eq_of_lt (by omega : c < 4294967296),
    boolVal]
  by_cases h : a ≤ c
  · have ha' : ¬ 2147483648 ≤ a := by omega
    have hc' : ¬ 2147483648 ≤ c := by omega
    simp [h, ha', hc']
  · have h' : ¬ (a ≤ c) := h
    have ha' : ¬ 2147483648 ≤ a := by omega
    have hc' : ¬ 2147483648 ≤ c := by omega
    simp [h', ha', hc']

theorem int_sub_mod_toNat (a b : Nat) (hb : b ≤ a) (ha : a < 4294967296) :
    (((a : Int) - (b : Int)) % 4294967296).toNat = a - b := by
  have hsub : ((a : Int) - (b : Int)) = (a - b : Nat) := by omega
  rw [hsub, Int.emod_eq_of_lt]
  · rw [Int.toNat_natCast]
  · omega
  · omega

theorem int_add_mod_toNat (a b : Nat) (h : a + b < 4294967296) :
    (((a : Int) + (b : Int)) % 4294967296).toNat = a + b := by
  have hsub : ((a : Int) + (b : Int)) = (a + b : Nat) := by omega
  rw [hsub, Int.emod_eq_of_lt]
  · rw [Int.toNat_natCast]
  · omega
  · omega

theorem evSubI32 (loc : Locals) (m : Mem) (ro : Bool) (a b : Nat) (aE bE : Expr)
    (ha : EvE Gen.prog ⟨loc, m, ro⟩ aE (.int IntTy.i32 a))
    (hb : EvE Gen.prog ⟨loc, m, ro⟩ bE (.int IntTy.i32 b))
    (hb_le : b ≤ a) (ha31 : a < 2147483648) (hb31 : b < 2147483648) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.bin .sub (some IntTy.i32) aE bE) (.int IntTy.i32 (a - b)) := by
  refine EvE.bin ha hb ?_
  have ha' : ¬ 2147483648 ≤ a := by omega
  have hb' : ¬ 2147483648 ≤ b := by omega
  have h1 : (-2147483648 : Int) ≤ (a : Int) - (b : Int) := by omega
  have h2 : (a : Int) - (b : Int) ≤ 2147483647 := by omega
  have hw : (a - b) % 4294967296 = a - b := Nat.mod_eq_of_lt (by omega)
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, IntTy.modulus,
    ha', hb', arith, IntTy.inRange, IntTy.minVal, IntTy.maxVal, IntTy.wrap, h1, h2, hw, int_sub_mod_toNat a b hb_le (by omega)]

theorem evAddI32 (loc : Locals) (m : Mem) (ro : Bool) (a b : Nat) (aE bE : Expr)
    (ha : EvE Gen.prog ⟨loc, m, ro⟩ aE (.int IntTy.i32 a))
    (hb : EvE Gen.prog ⟨loc, m, ro⟩ bE (.int IntTy.i32 b))
    (h : a + b < 2147483648) (ha31 : a < 2147483648) (hb31 : b < 2147483648) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.bin .add (some IntTy.i32) aE bE) (.int IntTy.i32 (a + b)) := by
  refine EvE.bin ha hb ?_
  have ha' : ¬ 2147483648 ≤ a := by omega
  have hb' : ¬ 2147483648 ≤ b := by omega
  have h1 : (-2147483648 : Int) ≤ (a : Int) + (b : Int) := by omega
  have h2 : (a : Int) + (b : Int) ≤ 2147483647 := by omega
  have hw : (a + b) % 4294967296 = a + b := Nat.mod_eq_of_lt (by omega)
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, IntTy.modulus,
    ha', hb', arith, IntTy.inRange, IntTy.minVal, IntTy.maxVal, IntTy.wrap, h1, h2, hw, int_add_mod_toNat a b (by omega)]

theorem charValueU_eq1 (n : Nat) (hn : n < 256)
    (h1a : 65 ≤ n) (h1b : n ≤ 90) :
    GlTF.B64.charValueU (UInt8.ofNat n) = n - 65 := by
  rw [charValueU_ofNat n hn]; simp [h1a, h1b]

theorem charValueU_eq2 (n : Nat) (hn : n < 256)
    (h1 : ¬ (65 ≤ n ∧ n ≤ 90)) (h2a : 97 ≤ n) (h2b : n ≤ 122) :
    GlTF.B64.charValueU (UInt8.ofNat n) = n - 97 + 26 := by
  rw [charValueU_ofNat n hn]; simp [h1, h2a, h2b]

theorem charValueU_eq3 (n : Nat) (hn : n < 256)
    (h1 : ¬ (65 ≤ n ∧ n ≤ 90)) (h2 : ¬ (97 ≤ n ∧ n ≤ 122))
    (h3a : 48 ≤ n) (h3b : n ≤ 57) :
    GlTF.B64.charValueU (UInt8.ofNat n) = n - 48 + 52 := by
  rw [charValueU_ofNat n hn]; simp [h1, h2, h3a, h3b]

theorem charValueU_eq4 (n : Nat) (hn : n < 256)
    (h1 : ¬ (65 ≤ n ∧ n ≤ 90)) (h2 : ¬ (97 ≤ n ∧ n ≤ 122))
    (h3 : ¬ (48 ≤ n ∧ n ≤ 57)) (h4 : n = 43) :
    GlTF.B64.charValueU (UInt8.ofNat n) = 62 := by
  rw [charValueU_ofNat n hn]; simp [h1, h2, h3, h4]

theorem charValueU_eq5 (n : Nat) (hn : n < 256)
    (h1 : ¬ (65 ≤ n ∧ n ≤ 90)) (h2 : ¬ (97 ≤ n ∧ n ≤ 122))
    (h3 : ¬ (48 ≤ n ∧ n ≤ 57)) (h4 : n ≠ 43) (h5 : n = 47) :
    GlTF.B64.charValueU (UInt8.ofNat n) = 63 := by
  rw [charValueU_ofNat n hn]; simp [h1, h2, h3, h4, h5]

theorem charValueU_eqM (n : Nat) (hn : n < 256)
    (h1 : ¬ (65 ≤ n ∧ n ≤ 90)) (h2 : ¬ (97 ≤ n ∧ n ≤ 122))
    (h3 : ¬ (48 ≤ n ∧ n ≤ 57)) (h4 : n ≠ 43) (h5 : n ≠ 47) :
    GlTF.B64.charValueU (UInt8.ofNat n) = 4294967295 := by
  rw [charValueU_ofNat n hn]; simp [h1, h2, h3, h4, h5]


def b64cE : Expr := .cast IntTy.i32 (.var 0)

def b64c1 : Stmt := .ite
  (.land (.bin .ge (some IntTy.i32) b64cE (.const (.int IntTy.i32 65)))
         (.bin .le (some IntTy.i32) b64cE (.const (.int IntTy.i32 90))))
  (.ret (some (.bin .sub (some IntTy.i32) b64cE (.const (.int IntTy.i32 65))))) .skip

def b64c2 : Stmt := .ite
  (.land (.bin .ge (some IntTy.i32) b64cE (.const (.int IntTy.i32 97)))
         (.bin .le (some IntTy.i32) b64cE (.const (.int IntTy.i32 122))))
  (.ret (some (.bin .add (some IntTy.i32)
    (.bin .sub (some IntTy.i32) b64cE (.const (.int IntTy.i32 97)))
    (.const (.int IntTy.i32 26))))) .skip

def b64c3 : Stmt := .ite
  (.land (.bin .ge (some IntTy.i32) b64cE (.const (.int IntTy.i32 48)))
         (.bin .le (some IntTy.i32) b64cE (.const (.int IntTy.i32 57))))
  (.ret (some (.bin .add (some IntTy.i32)
    (.bin .sub (some IntTy.i32) b64cE (.const (.int IntTy.i32 48)))
    (.const (.int IntTy.i32 52))))) .skip

def b64c4 : Stmt := .ite
  (.bin .eq (some IntTy.i32) b64cE (.const (.int IntTy.i32 43)))
  (.ret (some (.const (.int IntTy.i32 62)))) .skip

def b64c5 : Stmt := .ite
  (.bin .eq (some IntTy.i32) b64cE (.const (.int IntTy.i32 47)))
  (.ret (some (.const (.int IntTy.i32 63)))) .skip

def b64ret : Stmt := .ret (some (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))

def b64rest4 : Stmt := .seq b64c4 (.seq b64c5 b64ret)
def b64rest3 : Stmt := .seq b64c3 b64rest4
def b64rest2 : Stmt := .seq b64c2 b64rest3
def b64body : Stmt := .seq b64c1 b64rest2

theorem b64_body_eq : Gen.tg3__b64_decode_char.body = b64body := rfl

theorem b64_decode_char_correct (loc : Locals) (m : Mem) (ro : Bool) (n : Nat)
    (h0 : loc 0 = some (.int IntTy.u8 n)) (hn : n < 256) :
    ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__b64_decode_char.body
      (.ret (some (.int IntTy.i32 (GlTF.B64.charValueU (UInt8.ofNat n)))))
      ⟨loc, m, ro⟩ := by
  have hcE : EvE Gen.prog ⟨loc, m, ro⟩ b64cE (.int IntTy.i32 n) :=
    evCastU8I32 loc m ro n hn h0
  have hge (c : Nat) (hc : c < 2147483648) :
      EvE Gen.prog ⟨loc, m, ro⟩
        (.bin .ge (some IntTy.i32) b64cE (.const (.int IntTy.i32 c))) (boolVal (n ≥ c)) :=
    EvE.bin hcE (EvE.const _) (evalBin_ge_i32 n c (by omega) hc)
  have hle (c : Nat) (hc : c < 2147483648) :
      EvE Gen.prog ⟨loc, m, ro⟩
        (.bin .le (some IntTy.i32) b64cE (.const (.int IntTy.i32 c))) (boolVal (n ≤ c)) :=
    EvE.bin hcE (EvE.const _) (evalBin_le_i32 n c (by omega) hc)
  have heq (c : Nat) (hc : c < 2147483648) :
      EvE Gen.prog ⟨loc, m, ro⟩
        (.bin .eq (some IntTy.i32) b64cE (.const (.int IntTy.i32 c))) (boolVal (n = c)) :=
    EvE.bin hcE (EvE.const _) (evalBin_eq_i32 n c (by omega) hc)
  have rest4 (h1 : ¬ (65 ≤ n ∧ n ≤ 90)) (h2 : ¬ (97 ≤ n ∧ n ≤ 122))
      (h3 : ¬ (48 ≤ n ∧ n ≤ 57)) :
      ExS Gen.prog ⟨loc, m, ro⟩ b64rest4
        (.ret (some (.int IntTy.i32 (GlTF.B64.charValueU (UInt8.ofNat n)))))
        ⟨loc, m, ro⟩ := by
    by_cases h4 : n = 43
    · have hcond : EvE Gen.prog ⟨loc, m, ro⟩
          (.bin .eq (some IntTy.i32) b64cE (.const (.int IntTy.i32 43))) (boolVal true) :=
        by simpa [b64cE, h4] using heq 43 (by decide)
      rw [charValueU_eq4 n hn h1 h2 h3 h4]
      exact ExS.seq_ret (ExS.ite (bc := true) hcond (by simp [truthy, boolVal])
        (ExS.ret (EvE.const _)))
    · have hcond : EvE Gen.prog ⟨loc, m, ro⟩
          (.bin .eq (some IntTy.i32) b64cE (.const (.int IntTy.i32 43))) (boolVal false) :=
        by simpa [b64cE, h4] using heq 43 (by decide)
      apply ExS.seq (ExS.ite (bc := false) hcond (by simp [truthy, boolVal]) ExS.skip)
      by_cases h5 : n = 47
      · have hcond5 : EvE Gen.prog ⟨loc, m, ro⟩
            (.bin .eq (some IntTy.i32) b64cE (.const (.int IntTy.i32 47))) (boolVal true) :=
          by simpa [b64cE, h5] using heq 47 (by decide)
        rw [charValueU_eq5 n hn h1 h2 h3 h4 h5]
        exact ExS.seq_ret (ExS.ite (bc := true) hcond5 (by simp [truthy, boolVal])
          (ExS.ret (EvE.const _)))
      · have hcond5 : EvE Gen.prog ⟨loc, m, ro⟩
            (.bin .eq (some IntTy.i32) b64cE (.const (.int IntTy.i32 47))) (boolVal false) :=
          by simpa [b64cE, h5] using heq 47 (by decide)
        apply ExS.seq (ExS.ite (bc := false) hcond5 (by simp [truthy, boolVal]) ExS.skip)
        rw [charValueU_eqM n hn h1 h2 h3 h4 h5]
        exact ExS.ret (evNegOneI32 loc m ro)
  have rest3 (h1 : ¬ (65 ≤ n ∧ n ≤ 90)) (h2 : ¬ (97 ≤ n ∧ n ≤ 122)) :
      ExS Gen.prog ⟨loc, m, ro⟩ b64rest3
        (.ret (some (.int IntTy.i32 (GlTF.B64.charValueU (UInt8.ofNat n)))))
        ⟨loc, m, ro⟩ := by
    by_cases h3a : 48 ≤ n
    · by_cases h3b : n ≤ 57
      · have hcond : EvE Gen.prog ⟨loc, m, ro⟩
            (.land (.bin .ge (some IntTy.i32) b64cE (.const (.int IntTy.i32 48)))
              (.bin .le (some IntTy.i32) b64cE (.const (.int IntTy.i32 57)))) (boolVal true) :=
          EvE.land_true (hge 48 (by decide)) (by simp [truthy, boolVal, h3a])
            (hle 57 (by decide)) (by simp [truthy, boolVal, h3b])
        have hsub : EvE Gen.prog ⟨loc, m, ro⟩
            (.bin .sub (some IntTy.i32) b64cE (.const (.int IntTy.i32 48)))
            (.int IntTy.i32 (n - 48)) :=
          evSubI32 loc m ro n 48 b64cE (.const (.int IntTy.i32 48)) hcE (EvE.const _)
            h3a (by omega) (by decide)
        have hadd : EvE Gen.prog ⟨loc, m, ro⟩
            (.bin .add (some IntTy.i32)
              (.bin .sub (some IntTy.i32) b64cE (.const (.int IntTy.i32 48)))
              (.const (.int IntTy.i32 52)))
            (.int IntTy.i32 (n - 48 + 52)) :=
          evAddI32 loc m ro (n - 48) 52 _ (.const (.int IntTy.i32 52)) hsub (EvE.const _)
            (by omega) (by omega) (by decide)
        rw [charValueU_eq3 n hn h1 h2 h3a h3b]
        exact ExS.seq_ret (ExS.ite (bc := true) hcond (by simp [truthy, boolVal])
          (ExS.ret hadd))
      · have h3 : ¬ (48 ≤ n ∧ n ≤ 57) := by intro h; exact h3b h.2
        have hcond : EvE Gen.prog ⟨loc, m, ro⟩
            (.land (.bin .ge (some IntTy.i32) b64cE (.const (.int IntTy.i32 48)))
              (.bin .le (some IntTy.i32) b64cE (.const (.int IntTy.i32 57)))) (boolVal false) :=
          EvE.land_true (hge 48 (by decide)) (by simp [truthy, boolVal, h3a])
            (hle 57 (by decide)) (by simp [truthy, boolVal, h3b])
        exact ExS.seq (ExS.ite (bc := false) hcond (by simp [truthy, boolVal]) ExS.skip)
          (rest4 h1 h2 h3)
    · have h3 : ¬ (48 ≤ n ∧ n ≤ 57) := by intro h; exact h3a h.1
      have hcond : EvE Gen.prog ⟨loc, m, ro⟩
          (.land (.bin .ge (some IntTy.i32) b64cE (.const (.int IntTy.i32 48)))
            (.bin .le (some IntTy.i32) b64cE (.const (.int IntTy.i32 57)))) (boolVal false) :=
        EvE.land_false (hge 48 (by decide)) (by simp [truthy, boolVal, h3a])
      exact ExS.seq (ExS.ite (bc := false) hcond (by simp [truthy, boolVal]) ExS.skip)
        (rest4 h1 h2 h3)
  have rest2 (h1 : ¬ (65 ≤ n ∧ n ≤ 90)) :
      ExS Gen.prog ⟨loc, m, ro⟩ b64rest2
        (.ret (some (.int IntTy.i32 (GlTF.B64.charValueU (UInt8.ofNat n)))))
        ⟨loc, m, ro⟩ := by
    by_cases h2a : 97 ≤ n
    · by_cases h2b : n ≤ 122
      · have hcond : EvE Gen.prog ⟨loc, m, ro⟩
            (.land (.bin .ge (some IntTy.i32) b64cE (.const (.int IntTy.i32 97)))
              (.bin .le (some IntTy.i32) b64cE (.const (.int IntTy.i32 122)))) (boolVal true) :=
          EvE.land_true (hge 97 (by decide)) (by simp [truthy, boolVal, h2a])
            (hle 122 (by decide)) (by simp [truthy, boolVal, h2b])
        have hsub : EvE Gen.prog ⟨loc, m, ro⟩
            (.bin .sub (some IntTy.i32) b64cE (.const (.int IntTy.i32 97)))
            (.int IntTy.i32 (n - 97)) :=
          evSubI32 loc m ro n 97 b64cE (.const (.int IntTy.i32 97)) hcE (EvE.const _)
            h2a (by omega) (by decide)
        have hadd : EvE Gen.prog ⟨loc, m, ro⟩
            (.bin .add (some IntTy.i32)
              (.bin .sub (some IntTy.i32) b64cE (.const (.int IntTy.i32 97)))
              (.const (.int IntTy.i32 26)))
            (.int IntTy.i32 (n - 97 + 26)) :=
          evAddI32 loc m ro (n - 97) 26 _ (.const (.int IntTy.i32 26)) hsub (EvE.const _)
            (by omega) (by omega) (by decide)
        rw [charValueU_eq2 n hn h1 h2a h2b]
        exact ExS.seq_ret (ExS.ite (bc := true) hcond (by simp [truthy, boolVal])
          (ExS.ret hadd))
      · have h2 : ¬ (97 ≤ n ∧ n ≤ 122) := by intro h; exact h2b h.2
        have hcond : EvE Gen.prog ⟨loc, m, ro⟩
            (.land (.bin .ge (some IntTy.i32) b64cE (.const (.int IntTy.i32 97)))
              (.bin .le (some IntTy.i32) b64cE (.const (.int IntTy.i32 122)))) (boolVal false) :=
          EvE.land_true (hge 97 (by decide)) (by simp [truthy, boolVal, h2a])
            (hle 122 (by decide)) (by simp [truthy, boolVal, h2b])
        exact ExS.seq (ExS.ite (bc := false) hcond (by simp [truthy, boolVal]) ExS.skip)
          (rest3 h1 h2)
    · have h2 : ¬ (97 ≤ n ∧ n ≤ 122) := by intro h; exact h2a h.1
      have hcond : EvE Gen.prog ⟨loc, m, ro⟩
          (.land (.bin .ge (some IntTy.i32) b64cE (.const (.int IntTy.i32 97)))
            (.bin .le (some IntTy.i32) b64cE (.const (.int IntTy.i32 122)))) (boolVal false) :=
        EvE.land_false (hge 97 (by decide)) (by simp [truthy, boolVal, h2a])
      exact ExS.seq (ExS.ite (bc := false) hcond (by simp [truthy, boolVal]) ExS.skip)
        (rest3 h1 h2)
  rw [b64_body_eq]
  by_cases h1a : 65 ≤ n
  · by_cases h1b : n ≤ 90
    · have hcond : EvE Gen.prog ⟨loc, m, ro⟩
          (.land (.bin .ge (some IntTy.i32) b64cE (.const (.int IntTy.i32 65)))
            (.bin .le (some IntTy.i32) b64cE (.const (.int IntTy.i32 90)))) (boolVal true) :=
        EvE.land_true (hge 65 (by decide)) (by simp [truthy, boolVal, h1a])
          (hle 90 (by decide)) (by simp [truthy, boolVal, h1b])
      have hsub : EvE Gen.prog ⟨loc, m, ro⟩
          (.bin .sub (some IntTy.i32) b64cE (.const (.int IntTy.i32 65)))
          (.int IntTy.i32 (n - 65)) :=
        evSubI32 loc m ro n 65 b64cE (.const (.int IntTy.i32 65)) hcE (EvE.const _)
          h1a (by omega) (by decide)
      rw [charValueU_eq1 n hn h1a h1b]
      exact ExS.seq_ret (ExS.ite (bc := true) hcond (by simp [truthy, boolVal])
        (ExS.ret hsub))
    · have h1 : ¬ (65 ≤ n ∧ n ≤ 90) := by intro h; exact h1b h.2
      have hcond : EvE Gen.prog ⟨loc, m, ro⟩
          (.land (.bin .ge (some IntTy.i32) b64cE (.const (.int IntTy.i32 65)))
            (.bin .le (some IntTy.i32) b64cE (.const (.int IntTy.i32 90)))) (boolVal false) :=
        EvE.land_true (hge 65 (by decide)) (by simp [truthy, boolVal, h1a])
          (hle 90 (by decide)) (by simp [truthy, boolVal, h1b])
      exact ExS.seq (ExS.ite (bc := false) hcond (by simp [truthy, boolVal]) ExS.skip)
        (rest2 h1)
  · have h1 : ¬ (65 ≤ n ∧ n ≤ 90) := by intro h; exact h1a h.1
    have hcond : EvE Gen.prog ⟨loc, m, ro⟩
        (.land (.bin .ge (some IntTy.i32) b64cE (.const (.int IntTy.i32 65)))
          (.bin .le (some IntTy.i32) b64cE (.const (.int IntTy.i32 90)))) (boolVal false) :=
      EvE.land_false (hge 65 (by decide)) (by simp [truthy, boolVal, h1a])
    exact ExS.seq (ExS.ite (bc := false) hcond (by simp [truthy, boolVal]) ExS.skip)
      (rest2 h1)


/-! ## `tg3_accessor_byte_stride` -/

theorem t3_wrap32_ofNat (n : Nat) (hn : n < 4294967296) :
    GlTF.wrap32 (Int32.ofNat n) = n := by
  simp [GlTF.wrap32, Int32.ofNat, Int32.toBitVec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem t3_toInt_i32_wrap32 (n : Nat) (hn : n < 4294967296) :
    IntTy.toInt IntTy.i32 n = (BitVec.ofNat 32 n).toInt := by
  simp [IntTy.toInt, IntTy.i32, IntTy.modulus, BitVec.toInt, hn]
  by_cases h : n ≥ 2 ^ (32 - 1)
  · have h2 : ¬ 2 * n < 4294967296 := by omega
    simp [h, h2, Nat.mod_eq_of_lt hn]; omega
  · have h2 : 2 * n < 4294967296 := by omega
    simp [h, h2, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 4294967296)]
    omega

theorem t3_toInt_i32_wrap32' (ix : Int32) :
    IntTy.toInt IntTy.i32 (GlTF.wrap32 ix) = ix.toInt := by
  have hw : GlTF.wrap32 ix < 4294967296 := ix.toBitVec.isLt
  rw [t3_toInt_i32_wrap32 _ hw]
  simp [GlTF.wrap32, BitVec.ofNat_toNat]

theorem t3_int32_lt_iff_toInt (x y : Int32) : (x < y) ↔ (x.toInt < y.toInt) := by
  have h := BitVec.slt_iff_toInt_lt (x := x.toBitVec) (y := y.toBitVec)
  show (x.toBitVec.slt y.toBitVec = true) ↔ (x.toInt < y.toInt)
  rw [h]; rfl

theorem compSize_cases (ct : Int32) :
    componentSize ct = 1 ∨ componentSize ct = 2 ∨ componentSize ct = 4 ∨
    componentSize ct = 8 ∨ componentSize ct = -1 := by
  unfold componentSize
  by_cases h1 : ct = CT.byte ∨ ct = CT.ubyte
  · rcases h1 with rfl | rfl <;> decide
  · rw [if_neg h1]
    by_cases h2 : ct = CT.short ∨ ct = CT.ushort
    · rcases h2 with rfl | rfl <;> decide
    · rw [if_neg h2]
      by_cases h3 : ct = CT.int ∨ ct = CT.uint ∨ ct = CT.float
      · rcases h3 with rfl | rfl | rfl <;> decide
      · rw [if_neg h3]
        by_cases h4 : ct = CT.double
        · subst h4; decide
        · rw [if_neg h4]; simp

theorem numComp_cases (t : Int32) :
    numComponents t = 1 ∨ numComponents t = 2 ∨ numComponents t = 3 ∨
    numComponents t = 4 ∨ numComponents t = 9 ∨ numComponents t = 16 ∨
    numComponents t = -1 := by
  unfold numComponents
  by_cases h1 : t = AT.scalar
  · subst h1; decide
  · rw [if_neg h1]
    by_cases h2 : t = AT.vec2
    · subst h2; decide
    · rw [if_neg h2]
      by_cases h3 : t = AT.vec3
      · subst h3; decide
      · rw [if_neg h3]
        by_cases h4 : t = AT.vec4
        · subst h4; decide
        · rw [if_neg h4]
          by_cases h5 : t = AT.mat2
          · subst h5; decide
          · rw [if_neg h5]
            by_cases h6 : t = AT.mat3
            · subst h6; decide
            · rw [if_neg h6]
              by_cases h7 : t = AT.mat4
              · subst h7; decide
              · rw [if_neg h7]; simp


theorem evalBin_lt_i32_zero (a : Nat) (ha : a < 4294967296) :
    evalBin .lt (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 0)
      = .ok (boolVal (IntTy.toInt IntTy.i32 a < 0)) := by
  have hw32 : (0 : Nat) < 4294967296 := by decide
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32, IntTy.toInt, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hw32, boolVal]

theorem compSize_neg_iff (ct : Int32) :
    (componentSize ct < 0) ↔ componentSize ct = -1 := by
  rcases compSize_cases ct with h | h | h | h | h <;> rw [h] <;> decide

theorem numComp_neg_iff (ty : Int32) :
    (numComponents ty < 0) ↔ numComponents ty = -1 := by
  rcases numComp_cases ty with h | h | h | h | h | h | h <;> rw [h] <;> decide

theorem compNum_mul_eq (ct ty : Int32)
    (hc : componentSize ct ≠ -1) (hn : numComponents ty ≠ -1) :
    componentSize ct * numComponents ty =
      Int32.ofNat (GlTF.wrap32 (componentSize ct) * GlTF.wrap32 (numComponents ty)) := by
  rcases compSize_cases ct with h1 | h1 | h1 | h1 | h1 <;>
    rcases numComp_cases ty with h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
    simp_all <;> decide

theorem evalBin_mul_comp_num (ct ty : Int32)
    (hc : componentSize ct ≠ -1) (hn : numComponents ty ≠ -1) :
    evalBin .mul (some IntTy.i32)
      (.int IntTy.i32 (GlTF.wrap32 (componentSize ct)))
      (.int IntTy.i32 (GlTF.wrap32 (numComponents ty)))
      = .ok (.int IntTy.i32 (GlTF.wrap32 (componentSize ct * numComponents ty))) := by
  rcases compSize_cases ct with h1 | h1 | h1 | h1 | h1 <;>
    rcases numComp_cases ty with h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
    simp_all <;> rfl


theorem t3_int32_ofNat_wrap32 (x : Int32) : Int32.ofNat (GlTF.wrap32 x) = x := by
  apply Int32.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  simp [GlTF.wrap32, BitVec.toNat_ofNat]

theorem t3_w32 (x : Int32) : GlTF.wrap32 x < 4294967296 := x.toBitVec.isLt


theorem t3_varLoad (loc : Locals) (m : Mem) (ro : Bool) (i bf : Nat) (fblk : Block)
    (hp : loc i = some (.ptr bf 0)) (hm : m bf = some fblk)
    (o : Nat) (t : IntTy) (w : Nat) (hw : t.width / 8 = w) (ho : o + w ≤ fblk.length)
    (v : Nat) (hv : v < 256 ^ w)
    (he : List.take w (List.drop o fblk) = encodeLE w v) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.load (Ty.int t) (.field (.var i) o)) (.int t v) := by
  refine EvE.of_eq 25 (fun n => ?_)
  simp [Gen.prog, evalExpr, evalBin, evalBinInt, binInt, load, readBytes, ptrAddN, decodeLE_encodeLE,
    IntTy.toInt, IntTy.bytes, Ty.size, Nat.mod_eq_of_lt, isPtr, ptrEq, C.guard, hp, hm,
    show o ≤ fblk.length by omega, ho, hw, hv, Nat.mod_eq_of_lt hv, he,
    show t.width / 8 = w from hw]

theorem accessor_stride_fallthrough (loc : Locals) (m : Mem) (ro : Bool)
    (ap : Nat) (ablk : Block) (a : Accessor)
    (h0 : loc 0 = some (.ptr ap 0)) (hm : m ap = some ablk)
    (hab : 52 ≤ ablk.length)
    (hct : List.take 4 (List.drop 36 ablk) = encodeLE 4 (GlTF.wrap32 a.componentType))
    (hty : List.take 4 (List.drop 48 ablk) = encodeLE 4 (GlTF.wrap32 a.type)) :
    ∃ s', ExS Gen.prog ⟨loc, m, ro⟩
        (.seq (.call (some 2) 11 [(.load (.int IntTy.i32) (.field (.var 0) 36))])
          (.seq (.call (some 3) 12 [(.load (.int IntTy.i32) (.field (.var 0) 48))])
            (.seq (.ite
              (.lor (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
                    (.bin .lt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0))))
              (.ret (some (.un .neg IntTy.i32 (.const (.int IntTy.i32 1)))))
              .skip)
              (.ret (some (.bin .mul (some IntTy.i32) (.var 2) (.var 3)))))))
        (.ret (some (.int IntTy.i32
          (GlTF.wrap32 (GlTF.accessorByteStride a none))))) s' ∧
      s'.mem = m ∧ s'.ro = ro := by
  let ctVal : Nat := GlTF.wrap32 a.componentType
  let tyVal : Nat := GlTF.wrap32 a.type
  let compVal : Nat := GlTF.wrap32 (GlTF.componentSize a.componentType)
  let numVal : Nat := GlTF.wrap32 (GlTF.numComponents a.type)
  let c := GlTF.componentSize a.componentType
  let n := GlTF.numComponents a.type
  have hloadComp : EvE Gen.prog ⟨loc, m, ro⟩
      (.load (.int IntTy.i32) (.field (.var 0) 36)) (.int IntTy.i32 ctVal) :=
    t3_varLoad loc m ro 0 ap ablk h0 hm 36 IntTy.i32 4 (by rfl) (by omega)
      ctVal (t3_w32 _) hct
  have hflC : frameLocals Gen.tg3_component_size.params [.int IntTy.i32 ctVal] 0
      = some (.int IntTy.i32 ctVal) := by
    show (match List.idxOf? 0 [0] with | some k => [Val.int IntTy.i32 ctVal][k]? | none => none) = _
    rfl
  have hbodyC0 := component_size_correct
    (loc := frameLocals Gen.tg3_component_size.params [.int IntTy.i32 ctVal])
    (m := m) (ro := ro) (n := ctVal) hflC (t3_w32 _)
  have hvalC : GlTF.wrap32 (GlTF.componentSize (Int32.ofNat ctVal)) = compVal := by
    show GlTF.wrap32 (GlTF.componentSize (Int32.ofNat (GlTF.wrap32 a.componentType))) = _
    rw [t3_int32_ofNat_wrap32 a.componentType]
  have hbodyC : ExS Gen.prog
      ⟨frameLocals Gen.tg3_component_size.params [.int IntTy.i32 ctVal], m, ro⟩
      Gen.tg3_component_size.body
      (.ret (some (.int IntTy.i32 compVal)))
      ⟨frameLocals Gen.tg3_component_size.params [.int IntTy.i32 ctVal], m, ro⟩ := by
    have h := hbodyC0
    rw [hvalC] at h
    exact h
  have hcallC := ExS.call_dst (d := 2) (f := 11) (fn := Gen.tg3_component_size)
    (args := [.load (.int IntTy.i32) (.field (.var 0) 36)])
    (vs := [.int IntTy.i32 ctVal])
    (EvArgs.cons hloadComp EvArgs.nil) rfl rfl hbodyC
  have hcallC' : ExS Gen.prog ⟨loc, m, ro⟩
      (.call (some 2) 11 [(.load (.int IntTy.i32) (.field (.var 0) 36))]) .normal
      ⟨loc.upd 2 (.int IntTy.i32 compVal), m, ro⟩ := by
    simpa using hcallC
  let loc2 : Locals := loc.upd 2 (.int IntTy.i32 compVal)
  have hloc2_0 : loc2 0 = some (.ptr ap 0) := by
    show (loc.upd 2 (.int IntTy.i32 compVal)) 0 = _
    rw [show (loc.upd 2 (.int IntTy.i32 compVal)) 0 = loc 0 from by simp [Locals.upd]]
    exact h0
  have hloadTy : EvE Gen.prog ⟨loc2, m, ro⟩
      (.load (.int IntTy.i32) (.field (.var 0) 48)) (.int IntTy.i32 tyVal) :=
    t3_varLoad loc2 m ro 0 ap ablk hloc2_0 hm 48 IntTy.i32 4 (by rfl) (by omega)
      tyVal (t3_w32 _) hty
  have hflN : frameLocals Gen.tg3_num_components.params [.int IntTy.i32 tyVal] 0
      = some (.int IntTy.i32 tyVal) := by
    show (match List.idxOf? 0 [0] with | some k => [Val.int IntTy.i32 tyVal][k]? | none => none) = _
    rfl
  have hbodyN0 := num_components_correct
    (loc := frameLocals Gen.tg3_num_components.params [.int IntTy.i32 tyVal])
    (m := m) (ro := ro) (n := tyVal) hflN (t3_w32 _)
  have hvalN : GlTF.wrap32 (GlTF.numComponents (Int32.ofNat tyVal)) = numVal := by
    show GlTF.wrap32 (GlTF.numComponents (Int32.ofNat (GlTF.wrap32 a.type))) = _
    rw [t3_int32_ofNat_wrap32 a.type]
  have hbodyN : ExS Gen.prog
      ⟨frameLocals Gen.tg3_num_components.params [.int IntTy.i32 tyVal], m, ro⟩
      Gen.tg3_num_components.body
      (.ret (some (.int IntTy.i32 numVal)))
      ⟨frameLocals Gen.tg3_num_components.params [.int IntTy.i32 tyVal], m, ro⟩ := by
    have h := hbodyN0
    rw [hvalN] at h
    exact h
  have hcallN := ExS.call_dst (d := 3) (f := 12) (fn := Gen.tg3_num_components)
    (args := [.load (.int IntTy.i32) (.field (.var 0) 48)])
    (vs := [.int IntTy.i32 tyVal])
    (EvArgs.cons hloadTy EvArgs.nil) rfl rfl hbodyN
  have hcallN' : ExS Gen.prog ⟨loc2, m, ro⟩
      (.call (some 3) 12 [(.load (.int IntTy.i32) (.field (.var 0) 48))]) .normal
      ⟨loc2.upd 3 (.int IntTy.i32 numVal), m, ro⟩ := by
    simpa using hcallN
  let loc23 : Locals := loc2.upd 3 (.int IntTy.i32 numVal)
  have hloc23_2 : loc23 2 = some (.int IntTy.i32 compVal) := by
    show (loc2.upd 3 (.int IntTy.i32 numVal)) 2 = _
    rw [show (loc2.upd 3 (.int IntTy.i32 numVal)) 2 = loc2 2 from by simp [Locals.upd]]
    exact Locals.upd_same loc 2 _
  have hloc23_3 : loc23 3 = some (.int IntTy.i32 numVal) := Locals.upd_same loc2 3 _
  -- comparisons
  have hnegC : EvE Gen.prog ⟨loc23, m, ro⟩
      (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
      (boolVal (IntTy.toInt IntTy.i32 compVal < 0)) := by
    refine EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc23, m, ro⟩) (i := 2) hloc23_2)
      (EvE.const _) ?_
    exact evalBin_lt_i32_zero compVal (t3_w32 _)
  have hnegN : EvE Gen.prog ⟨loc23, m, ro⟩
      (.bin .lt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
      (boolVal (IntTy.toInt IntTy.i32 numVal < 0)) := by
    refine EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc23, m, ro⟩) (i := 3) hloc23_3)
      (EvE.const _) ?_
    exact evalBin_lt_i32_zero numVal (t3_w32 _)
  have htoC : IntTy.toInt IntTy.i32 compVal = c.toInt := t3_toInt_i32_wrap32' c
  have htoN : IntTy.toInt IntTy.i32 numVal = n.toInt := t3_toInt_i32_wrap32' n
  have hcneg_iff : (IntTy.toInt IntTy.i32 compVal < 0) ↔ (c < 0) := by
    rw [htoC]
    exact (t3_int32_lt_iff_toInt c 0).symm
  have hnneg_iff : (IntTy.toInt IntTy.i32 numVal < 0) ↔ (n < 0) := by
    rw [htoN]
    exact (t3_int32_lt_iff_toInt n 0).symm
  let bC : Bool := decide (c < 0)
  let bN : Bool := decide (n < 0)
  have hnegCb : EvE Gen.prog ⟨loc23, m, ro⟩
      (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
      (boolVal bC) := by
    have hd : decide (IntTy.toInt IntTy.i32 compVal < 0) = bC := by
      show decide (IntTy.toInt IntTy.i32 compVal < 0) = decide (c < 0)
      exact decide_eq_decide.mpr hcneg_iff
    have h := hnegC
    rw [hd] at h
    exact h
  have hnegNb : EvE Gen.prog ⟨loc23, m, ro⟩
      (.bin .lt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0)))
      (boolVal bN) := by
    have hd : decide (IntTy.toInt IntTy.i32 numVal < 0) = bN := by
      show decide (IntTy.toInt IntTy.i32 numVal < 0) = decide (n < 0)
      exact decide_eq_decide.mpr hnneg_iff
    have h := hnegN
    rw [hd] at h
    exact h
  have hlor : EvE Gen.prog ⟨loc23, m, ro⟩
      (.lor (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
            (.bin .lt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0))))
      (boolVal (bC || bN)) := by
    by_cases hCb : bC = true
    · have h1 := EvE.lor_true (b := (.bin .lt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0))))
        hnegCb (by rw [hCb]; exact truthy_boolVal true)
      simpa [hCb] using h1
    · have hCf : bC = false := Bool.eq_false_iff.mpr hCb
      have h1 := EvE.lor_false hnegCb (by rw [hCf]; exact truthy_boolVal false)
        hnegNb (truthy_boolVal bN)
      simpa [hCf] using h1
  -- result construction via cases on condition
  let s23 : State := ⟨loc23, m, ro⟩
  have hiteNeg : ExS Gen.prog s23
      (.seq (.ite
        (.lor (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
              (.bin .lt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0))))
        (.ret (some (.un .neg IntTy.i32 (.const (.int IntTy.i32 1)))))
        .skip)
        (.ret (some (.bin .mul (some IntTy.i32) (.var 2) (.var 3)))))
      (.ret (some (.int IntTy.i32 (GlTF.wrap32 (GlTF.accessorByteStride a none))))) s23 := by
    by_cases hcond : (bC || bN) = true
    · have hneg : (c < 0 || n < 0) = true := by
        simpa only [bC, bN] using hcond
      have hspec : GlTF.wrap32 (GlTF.accessorByteStride a none) = 4294967295 := by
        show GlTF.wrap32 (if c < 0 || n < 0 then (-1 : Int32) else c * n) = 4294967295
        rw [hneg]
        show GlTF.wrap32 (-1 : Int32) = 4294967295
        decide
      have hretEv : EvE Gen.prog s23
          (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))) (.int IntTy.i32 4294967295) :=
        evNegOneI32 loc23 m ro
      have hret : ExS Gen.prog s23
          (.ret (some (.un .neg IntTy.i32 (.const (.int IntTy.i32 1)))))
          (.ret (some (.int IntTy.i32 (GlTF.wrap32 (GlTF.accessorByteStride a none))))) s23 := by
        rw [hspec]
        exact ExS.ret hretEv
      have htr : truthy (boolVal (bC || bN)) = .ok true := by
        rw [hcond]; exact truthy_boolVal true
      have hite : ExS Gen.prog s23
          (.ite
            (.lor (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
                  (.bin .lt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0))))
            (.ret (some (.un .neg IntTy.i32 (.const (.int IntTy.i32 1)))))
            .skip)
          (.ret (some (.int IntTy.i32 (GlTF.wrap32 (GlTF.accessorByteStride a none))))) s23 :=
        ExS.ite (bc := true) hlor htr
          (a := (.ret (some (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))))
          (b := .skip) hret
      exact ExS.seq_ret hite
    · have hcf : (bC || bN) = false := Bool.eq_false_iff.mpr hcond
      have hneg : (c < 0 || n < 0) = false := by
        simpa only [bC, bN] using hcf
      have hskip : ExS Gen.prog s23
          (.ite
            (.lor (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
                  (.bin .lt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0))))
            (.ret (some (.un .neg IntTy.i32 (.const (.int IntTy.i32 1)))))
            .skip)
          .normal s23 :=
        ExS.ite (bc := false) hlor (by rw [hcf]; exact truthy_boolVal false) ExS.skip
      have hc0 : c ≠ -1 := by
        intro he
        have hbCt : bC = true := by
          show decide (c < 0) = true
          rw [he]; decide
        have h : (bC || bN) = true := by rw [hbCt]; rfl
        rw [hneg] at h; simp at h
      have hn0 : n ≠ -1 := by
        intro he
        have hbNt : bN = true := by
          show decide (n < 0) = true
          rw [he]; decide
        have h : (bC || bN) = true := by rw [hbNt]; simp
        rw [hneg] at h; simp at h
      have hmulEv : EvE Gen.prog s23
          (.bin .mul (some IntTy.i32) (.var 2) (.var 3))
          (.int IntTy.i32 (GlTF.wrap32 (GlTF.accessorByteStride a none))) := by
        have hmul := EvE.bin (EvE.var (p := Gen.prog) (s := s23) (i := 2) hloc23_2)
          (EvE.var (p := Gen.prog) (s := s23) (i := 3) hloc23_3)
          (evalBin_mul_comp_num a.componentType a.type hc0 hn0)
        have hspec : GlTF.accessorByteStride a none = c * n := by
          show (if c < 0 || n < 0 then (-1 : Int32) else c * n) = c * n
          rw [hneg]
          simp
        rw [hspec]
        exact hmul
      exact ExS.seq hskip (ExS.ret hmulEv)
  have htail := hiteNeg
  have hpost : ExS Gen.prog ⟨loc, m, ro⟩
      (.seq (.call (some 2) 11 [(.load (.int IntTy.i32) (.field (.var 0) 36))])
        (.seq (.call (some 3) 12 [(.load (.int IntTy.i32) (.field (.var 0) 48))])
          (.seq (.ite
            (.lor (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
                  (.bin .lt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0))))
            (.ret (some (.un .neg IntTy.i32 (.const (.int IntTy.i32 1)))))
            .skip)
            (.ret (some (.bin .mul (some IntTy.i32) (.var 2) (.var 3)))))))
      (.ret (some (.int IntTy.i32 (GlTF.wrap32 (GlTF.accessorByteStride a none)))))
      s23 :=
    ExS.seq hcallC' (ExS.seq hcallN' htail)
  exact ⟨s23, hpost, rfl, rfl⟩


def firstCondExpr : Expr :=
  .land (.var 1)
    (.bin .gt (some IntTy.u32) (.load (.int IntTy.u32) (.field (.var 1) 40))
      (.cast IntTy.u32 (.const (.int IntTy.i32 0))))

theorem t3_evalBin_gt_u32 (a c : Nat) (ha : a < 4294967296) (hc : c < 4294967296) :
    evalBin .gt (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 c)
      = .ok (boolVal (a > c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem accessor_byte_stride_none (loc : Locals) (m : Mem) (ro : Bool)
    (ap : Nat) (ablk : Block) (a : Accessor)
    (h0 : loc 0 = some (.ptr ap 0)) (h1 : loc 1 = some .null)
    (hm : m ap = some ablk) (hab : 52 ≤ ablk.length)
    (hct : List.take 4 (List.drop 36 ablk) = encodeLE 4 (GlTF.wrap32 a.componentType))
    (hty : List.take 4 (List.drop 48 ablk) = encodeLE 4 (GlTF.wrap32 a.type)) :
    ∃ s', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3_accessor_byte_stride.body
        (.ret (some (.int IntTy.i32
          (GlTF.wrap32 (GlTF.accessorByteStride a none))))) s' ∧
      s'.mem = m ∧ s'.ro = ro := by
  have hvar1 : EvE Gen.prog ⟨loc, m, ro⟩ (.var 1) .null :=
    EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 1) h1
  have hnt : truthy (.null : Val) = .ok false := rfl
  have hcond : EvE Gen.prog ⟨loc, m, ro⟩ firstCondExpr (boolVal false) := by
    simpa [firstCondExpr] using EvE.land_false hvar1 hnt
  have hfirst : ExS Gen.prog ⟨loc, m, ro⟩
      (.ite firstCondExpr
        (.ret (some (.cast IntTy.i32 (.load (.int IntTy.u32) (.field (.var 1) 40)))))
        .skip)
      .normal ⟨loc, m, ro⟩ :=
    ExS.ite (bc := false) hcond (truthy_boolVal false)
      (a := (.ret (some (.cast IntTy.i32 (.load (.int IntTy.u32) (.field (.var 1) 40))))))
      (b := .skip) ExS.skip
  obtain ⟨s', htail, hmem, hro⟩ :=
    accessor_stride_fallthrough loc m ro ap ablk a h0 hm hab hct hty
  refine ⟨s', ?_, hmem, hro⟩
  have hfull := ExS.seq hfirst htail
  simpa [Gen.tg3_accessor_byte_stride, firstCondExpr, IntTy.u32, IntTy.i32] using hfull

theorem accessor_byte_stride_some (loc : Locals) (m : Mem) (ro : Bool)
    (ap : Nat) (ablk : Block) (a : Accessor) (bv : BufferView)
    (bp : Nat) (bvblk : Block)
    (h0 : loc 0 = some (.ptr ap 0)) (h1 : loc 1 = some (.ptr bp 0))
    (hm : m ap = some ablk) (hab : 52 ≤ ablk.length)
    (hct : List.take 4 (List.drop 36 ablk) = encodeLE 4 (GlTF.wrap32 a.componentType))
    (hty : List.take 4 (List.drop 48 ablk) = encodeLE 4 (GlTF.wrap32 a.type))
    (hmbv : m bp = some bvblk) (hbvlen : 44 ≤ bvblk.length)
    (hstride : List.take 4 (List.drop 40 bvblk) = encodeLE 4 bv.byteStride.toNat) :
    ∃ s', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3_accessor_byte_stride.body
        (.ret (some (.int IntTy.i32
          (GlTF.wrap32 (GlTF.accessorByteStride a (some bv)))))) s' ∧
      s'.mem = m ∧ s'.ro = ro := by
  let s0 : State := ⟨loc, m, ro⟩
  let s : Nat := bv.byteStride.toNat
  have hs32 : s < 4294967296 := by simpa [s] using bv.byteStride.toNat_lt
  have hvar1 : EvE Gen.prog s0 (.var 1) (.ptr bp 0) :=
    EvE.var (p := Gen.prog) (s := s0) (i := 1) h1
  have hptrTruth : truthy (.ptr bp 0 : Val) = .ok true := rfl
  have hloadS : EvE Gen.prog s0
      (.load (.int IntTy.u32) (.field (.var 1) 40)) (.int IntTy.u32 s) :=
    t3_varLoad loc m ro 1 bp bvblk h1 hmbv 40 IntTy.u32 4 (by rfl) (by omega)
      s hs32 hstride
  have hcast0 : EvE Gen.prog s0
      (.cast IntTy.u32 (.const (.int IntTy.i32 0))) (.int IntTy.u32 0) := by
    refine EvE.cast (EvE.const _) ?_
    simp [evalCast, IntTy.u32, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]
  have hgt : EvE Gen.prog s0
      (.bin .gt (some IntTy.u32) (.load (.int IntTy.u32) (.field (.var 1) 40))
        (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
      (boolVal (decide (s > 0))) :=
    EvE.bin hloadS hcast0 (t3_evalBin_gt_u32 s 0 hs32 (by decide))
  have hcond : EvE Gen.prog s0 firstCondExpr (boolVal (decide (s > 0))) := by
    simpa [firstCondExpr] using
      EvE.land_true hvar1 hptrTruth hgt (truthy_boolVal (decide (s > 0)))
  have hcastRule : evalCast IntTy.i32 (.int IntTy.u32 s) =
      .ok (.int IntTy.i32 (GlTF.wrap32 (Int32.ofNat s))) := by
    rw [t3_wrap32_ofNat s hs32]
    simp [evalCast, IntTy.i32, IntTy.u32, IntTy.modulus, Nat.mod_eq_of_lt hs32]
  cases hs : decide (s > 0) with
  | true =>
    have hsne : bv.byteStride.toNat ≠ 0 := by
      intro hz
      have hsz : s = 0 := by simpa [s] using hz
      rw [hsz] at hs; simp at hs
    have hspec : GlTF.accessorByteStride a (some bv) = Int32.ofNat s := by
      unfold GlTF.accessorByteStride
      have hne : (bv.byteStride.toNat != 0) = true := by
        simp [bne_iff_ne, hsne]
      simp [hne]
      rfl
    have hcastEv : EvE Gen.prog s0
        (.cast IntTy.i32 (.load (.int IntTy.u32) (.field (.var 1) 40)))
        (.int IntTy.i32 (GlTF.wrap32 (GlTF.accessorByteStride a (some bv)))) := by
      rw [hspec]
      exact EvE.cast hloadS hcastRule
    have htr : truthy (boolVal true) = .ok true := truthy_boolVal true
    have hcondT : EvE Gen.prog s0 firstCondExpr (boolVal true) := by
      simpa [hs] using hcond
    have hfirst : ExS Gen.prog s0
        (.ite firstCondExpr
          (.ret (some (.cast IntTy.i32 (.load (.int IntTy.u32) (.field (.var 1) 40)))))
          .skip)
        (.ret (some (.int IntTy.i32
          (GlTF.wrap32 (GlTF.accessorByteStride a (some bv)))))) s0 :=
      ExS.ite (bc := true) hcondT htr
        (a := (.ret (some (.cast IntTy.i32 (.load (.int IntTy.u32) (.field (.var 1) 40))))))
        (b := .skip) (ExS.ret hcastEv)
    have hfull := ExS.seq_ret (b := (.seq
      (.call (some 2) 11 [(.load (.int IntTy.i32) (.field (.var 0) 36))])
      (.seq (.call (some 3) 12 [(.load (.int IntTy.i32) (.field (.var 0) 48))])
        (.seq (.ite
          (.lor (.bin .lt (some IntTy.i32) (.var 2) (.const (.int IntTy.i32 0)))
                (.bin .lt (some IntTy.i32) (.var 3) (.const (.int IntTy.i32 0))))
          (.ret (some (.un .neg IntTy.i32 (.const (.int IntTy.i32 1)))))
          .skip)
          (.ret (some (.bin .mul (some IntTy.i32) (.var 2) (.var 3)))))))) hfirst
    refine ⟨s0, ?_, rfl, rfl⟩
    simpa [Gen.tg3_accessor_byte_stride, firstCondExpr, IntTy.u32, IntTy.i32] using hfull
  | false =>
    have hsz : s = 0 := by
      have hnot : ¬ (s > 0) := decide_eq_false_iff_not.mp hs
      omega
    have hstr0 : bv.byteStride.toNat = 0 := by simpa [s] using hsz
    have hspecEq : GlTF.wrap32 (GlTF.accessorByteStride a (some bv)) =
        GlTF.wrap32 (GlTF.accessorByteStride a none) := by
      unfold GlTF.accessorByteStride
      simp [hstr0]
    have htr : truthy (boolVal false) = .ok false := truthy_boolVal false
    have hcondF : EvE Gen.prog s0 firstCondExpr (boolVal false) := by
      simpa [hs] using hcond
    have hfirst : ExS Gen.prog s0
        (.ite firstCondExpr
          (.ret (some (.cast IntTy.i32 (.load (.int IntTy.u32) (.field (.var 1) 40)))))
          .skip)
        .normal s0 :=
      ExS.ite (bc := false) hcondF htr
        (a := (.ret (some (.cast IntTy.i32 (.load (.int IntTy.u32) (.field (.var 1) 40))))))
        (b := .skip) ExS.skip
    obtain ⟨s', htail, hmem, hro⟩ :=
      accessor_stride_fallthrough loc m ro ap ablk a h0 hm hab hct hty
    have hfull : ExS Gen.prog s0 Gen.tg3_accessor_byte_stride.body
        (.ret (some (.int IntTy.i32
          (GlTF.wrap32 (GlTF.accessorByteStride a none))))) s' := by
      have h := ExS.seq hfirst htail
      simpa [Gen.tg3_accessor_byte_stride, firstCondExpr, IntTy.u32, IntTy.i32] using h
    refine ⟨s', ?_, hmem, hro⟩
    rw [hspecEq]
    exact hfull

theorem accessor_byte_stride_correct (loc : Locals) (m : Mem) (ro : Bool)
    (ap : Nat) (ablk : Block) (a : Accessor)
    (h0 : loc 0 = some (.ptr ap 0))
    (hm : m ap = some ablk) (hab : 52 ≤ ablk.length)
    (hct : List.take 4 (List.drop 36 ablk) = encodeLE 4 (GlTF.wrap32 a.componentType))
    (hty : List.take 4 (List.drop 48 ablk) = encodeLE 4 (GlTF.wrap32 a.type))
    (bv : Option BufferView) (bp : Nat) (bvblk : Block)
    (h1 : match bv with
      | none => loc 1 = some .null
      | some _ => loc 1 = some (.ptr bp 0))
    (hmbv : match bv with | none => True | some _ => m bp = some bvblk)
    (hbvlen : match bv with | none => True | some _ => 44 ≤ bvblk.length)
    (hstride : match bv with
      | none => True
      | some b => List.take 4 (List.drop 40 bvblk) = encodeLE 4 b.byteStride.toNat) :
    ∃ s', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3_accessor_byte_stride.body
        (.ret (some (.int IntTy.i32
          (GlTF.wrap32 (GlTF.accessorByteStride a bv))))) s' ∧
      s'.mem = m ∧ s'.ro = ro := by
  cases bv with
  | none =>
    simp only at h1 hmbv hbvlen hstride
    exact accessor_byte_stride_none loc m ro ap ablk a h0 h1 hm hab hct hty
  | some bv =>
    simp only at h1 hmbv hbvlen hstride
    exact accessor_byte_stride_some loc m ro ap ablk a bv bp bvblk
      h0 h1 hm hab hct hty hmbv hbvlen hstride


theorem u8_ofNat_toNat (c : UInt8) : UInt8.ofNat c.toNat = c := by cases c with | ofBitVec bv => simp
theorem int32_toInt_ofNat (n : Nat) (hn : n < 4294967296) :
    (Int32.ofNat n).toInt =
      if n < 2147483648 then (n : Int) else (n : Int) - 4294967296 := by
  have h1 := t3_toInt_i32_wrap32' (Int32.ofNat n)
  rw [t3_wrap32_ofNat n hn] at h1
  rw [← h1, t3_toInt_i32_wrap32 n hn]
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  by_cases h : n < 2147483648
  · rw [if_pos (by omega : 2 * n < 4294967296), if_pos h]
  · rw [if_neg (by omega : ¬ 2 * n < 4294967296), if_neg h]
    rw [show (2 ^ 32 : Nat) = 4294967296 by decide]
    rfl
theorem int32_ofNat_neg_iff (n : Nat) (hn : n < 4294967296) :
    (Int32.ofNat n < 0) ↔ 2147483648 ≤ n := by
  rw [t3_int32_lt_iff_toInt, int32_toInt_ofNat n hn]
  by_cases h : n < 2147483648
  · rw [if_pos h]; simp; omega
  · rw [if_neg h]; simp; omega

theorem charValue_eq_ofNat_ofNat (n : Nat) (hn : n < 256) :
    GlTF.B64.charValue (UInt8.ofNat n) = Int32.ofNat (GlTF.B64.charValueU (UInt8.ofNat n)) := by
  simp only [GlTF.B64.charValue, GlTF.B64.charValueU, UInt8.toNat_ofNat, Nat.mod_eq_of_lt hn]
  split
  next h1 => rfl
  next h1 =>
    split
    next h2 => rfl
    next h2 =>
      split
      next h3 => rfl
      next h3 =>
        split
        next h4 => rfl
        next h4 =>
          split
          next h5 => rfl
          next h5 => decide

theorem charValue_eq_ofNat (c : UInt8) :
    GlTF.B64.charValue c = Int32.ofNat (GlTF.B64.charValueU c) := by
  have hc : UInt8.ofNat c.toNat = c := u8_ofNat_toNat c
  rw [← hc]
  exact charValue_eq_ofNat_ofNat c.toNat (UInt8.toNat_lt c)

theorem charValueU_lt (c : UInt8) : GlTF.B64.charValueU c < 4294967296 := by
  have hc : UInt8.ofNat c.toNat = c := u8_ofNat_toNat c
  rw [← hc, charValueU_ofNat c.toNat (UInt8.toNat_lt c)]
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split
        · omega
        · split <;> omega

theorem t3_toInt_i32_charValueU_eq (c : UInt8) :
    IntTy.toInt IntTy.i32 (GlTF.B64.charValueU c) = (GlTF.B64.charValue c).toInt := by
  rw [charValue_eq_ofNat c]
  have h := t3_toInt_i32_wrap32' (Int32.ofNat (GlTF.B64.charValueU c))
  rw [t3_wrap32_ofNat (GlTF.B64.charValueU c) (charValueU_lt c)] at h
  exact h

theorem charValueU_toInt_neg_iff (c : UInt8) :
    (IntTy.toInt IntTy.i32 (GlTF.B64.charValueU c) < 0) ↔ (GlTF.B64.charValue c < 0) := by
  rw [t3_toInt_i32_charValueU_eq, t3_int32_lt_iff_toInt]
  rfl

theorem charValueU_lt64_or_max (c : UInt8) :
    GlTF.B64.charValueU c < 64 ∨ GlTF.B64.charValueU c = 4294967295 := by
  have hc : UInt8.ofNat c.toNat = c := u8_ofNat_toNat c
  rw [← hc, charValueU_ofNat c.toNat (UInt8.toNat_lt c)]
  split
  · left; omega
  · split
    · left; omega
    · split
      · left; omega
      · split
        · left; omega
        · split
          · left; omega
          · right; rfl

theorem charValueU_valid (c : UInt8) (h : ¬ GlTF.B64.charValue c < 0) :
    GlTF.B64.charValueU c < 64 ∧ GlTF.wrap32 (GlTF.B64.charValue c) = GlTF.B64.charValueU c := by
  rcases charValueU_lt64_or_max c with hlt | hmax
  · refine ⟨hlt, ?_⟩
    rw [charValue_eq_ofNat c, t3_wrap32_ofNat _ (charValueU_lt c)]
  · exfalso
    apply h
    rw [charValue_eq_ofNat c, hmax]
    decide


theorem evalBin_shl_u32_6 (a : Nat) (ha : a < 4294967296) :
    evalBin .shl (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.i32 6)
      = .ok (.int IntTy.u32 (a * 64 % 4294967296)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.i32, IntTy.toInt,
    IntTy.modulus, IntTy.width, Nat.mod_eq_of_lt ha, C.guard]

theorem evalBin_bor_u32 (a b : Nat) (ha : a < 4294967296) (hb : b < 4294967296) :
    evalBin .bor (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 b)
      = .ok (.int IntTy.u32 (a ||| b)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem evalBin_band_u32_255 (a : Nat) (ha : a < 4294967296) :
    evalBin .band (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 255)
      = .ok (.int IntTy.u32 (a &&& 255)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, show (255 : Nat) < 4294967296 by decide, C.guard]

theorem evalBin_shr_u32_i32 (a k : Nat) (ha : a < 4294967296) (hk : k < 32) :
    evalBin .shr (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.i32 k)
      = .ok (.int IntTy.u32 (a / 2 ^ k)) := by
  have hki : IntTy.toInt IntTy.i32 k = (k : Int) := by
    simp [IntTy.toInt, IntTy.i32, IntTy.modulus]; omega
  have hk31' : ¬ 2147483648 ≤ k := by omega
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.i32, IntTy.modulus,
    IntTy.toInt, IntTy.width, hki, hk31', show (k : Int) < 32 from by omega,
    Nat.mod_eq_of_lt ha, C.guard]

theorem evalCast_u32_i32_lt (v : Nat) (hv : v < 64) :
    evalCast IntTy.u32 (.int IntTy.i32 v) = .ok (.int IntTy.u32 v) := by
  have hmod : ((v : Int) % 4294967296).toNat = v := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  have hev : evalCast IntTy.u32 (.int IntTy.i32 v) =
      .ok (.int IntTy.u32 (IntTy.wrap IntTy.u32 (IntTy.toInt IntTy.i32 v))) := by
    simp [evalCast, IntTy.i32]
  rw [hev]
  have hti : IntTy.toInt IntTy.i32 v = (v : Int) := by
    simp only [IntTy.toInt, IntTy.i32, IntTy.modulus, true_and]
    rw [if_neg (by omega)]
  rw [hti]
  simp only [IntTy.wrap, IntTy.u32, IntTy.modulus]
  rw [show (2 ^ 32 : Nat) = 4294967296 by decide]
  change Res.ok (Val.int IntTy.u32 ((v : Int) % 4294967296).toNat) =
    Res.ok (Val.int IntTy.u32 v)
  rw [hmod]

theorem evalCast_u8_u32 (v : Nat) :
    evalCast IntTy.u8 (.int IntTy.u32 v) = .ok (.int IntTy.u8 (v % 256)) := by
  simp [evalCast, IntTy.u32, IntTy.u8, IntTy.modulus]

theorem evalCast_u64_u32 (v : Nat) (hv : v < 4294967296) :
    evalCast IntTy.u64 (.int IntTy.u32 v) = .ok (.int IntTy.u64 v) := by
  simp [evalCast, IntTy.u64, IntTy.u32, IntTy.modulus, Nat.mod_eq_of_lt hv,
    Nat.mod_eq_of_lt (show v < 18446744073709551616 by omega)]

theorem evalCast_u64_u64 (v : Nat) :
    evalCast IntTy.u64 (.int IntTy.u64 v) = .ok (.int IntTy.u64 (v % 18446744073709551616)) := by
  simp [evalCast, IntTy.u64, IntTy.modulus]

theorem foldl_take_succ {α β : Type} (f : β → α → β) (l : List α) (init : β)
    (i : Nat) (hi : i < l.length) :
    (l.take (i + 1)).foldl f init = f ((l.take i).foldl f init) l[i] := by
  rw [List.take_add_one]
  rw [List.getElem?_eq_getElem hi]
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, Option.toList_some]

theorem Mem.upd_same_val (m : Mem) (b : Nat) (blk : Block) (h : m b = some blk) :
    m.upd b blk = m := by
  funext b'
  by_cases hb : b' = b
  · subst hb; simp [Mem.upd, h]
  · simp [Mem.upd, hb]

theorem load_i8_byte (m : Mem) (b : Nat) (blk : Block) (o : Nat) (c : UInt8)
    (hm : m b = some blk) (ho : o < blk.length) (hc : blk[o]? = some c) :
    load m (.int IntTy.i8) (.ptr b o) = .ok (.int IntTy.i8 c.toNat) := by
  have hce : blk[o] = c := by
    rw [List.getElem?_eq_getElem ho] at hc
    exact Option.some.inj hc
  have hdrop : blk.drop o = c :: blk.drop (o + 1) := by
    rw [List.drop_eq_getElem_cons ho, hce]
  simp [load, readBytes, hm, Ty.size, IntTy.i8, IntTy.bytes, IntTy.width, hdrop, decodeLE,
    show o + 1 ≤ blk.length by omega]

theorem evalBin_lt_u64 (a c : Nat) (ha : a < 18446744073709551616)
    (hc : c < 18446744073709551616) :
    evalBin .lt (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 c)
      = .ok (boolVal (a < c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem evalBin_add_u64_t3 (a b : Nat) (ha : a < 18446744073709551616)
    (hb : b < 18446744073709551616) :
    evalBin .add (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 b)
      = .ok (.int IntTy.u64 ((a + b) % 18446744073709551616)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem evalCast_u64_u64_lt (v : Nat) (hv : v < 18446744073709551616) :
    evalCast IntTy.u64 (.int IntTy.u64 v) = .ok (.int IntTy.u64 v) := by
  simp [evalCast, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt hv]

theorem evalCast_u64_u32_lt (v : Nat) (hv : v < 4294967296) :
    evalCast IntTy.u64 (.int IntTy.u32 v) = .ok (.int IntTy.u64 v) := by
  simp [evalCast, IntTy.u64, IntTy.u32, IntTy.modulus, Nat.mod_eq_of_lt hv,
    Nat.mod_eq_of_lt (show v < 18446744073709551616 by omega)]

theorem evalCast_u32_i32_val (v : Nat) (hv : v < 64) :
    evalCast IntTy.u32 (.int IntTy.i32 v) = .ok (.int IntTy.u32 v) :=
  evalCast_u32_i32_lt v hv

theorem b64_and255 (x : Nat) : x &&& 255 = x % 256 := by
  have h := Nat.and_two_pow_sub_one_eq_mod x 8
  rw [show (2 ^ 8 : Nat) = 256 by decide] at h
  exact h

def b64LoopCond : Expr := .bin .lt (some IntTy.u64) (.var 4) (.var 1)
def b64LoadChar : Expr :=
  .cast IntTy.u8 (.load (Ty.int IntTy.i8) (.index (.var 0) (.var 4) 1))
def b64ValNeg : Expr := .bin .lt (some IntTy.i32) (.var 8) (.const (.int IntTy.i32 0))
def b64ShiftExpr : Expr :=
  .bin .shl (some IntTy.u32) (.var 6) (.const (.int IntTy.i32 6))
def b64AccumExpr : Expr :=
  .bin .bor (some IntTy.u32) b64ShiftExpr (.cast IntTy.u32 (.var 8))
def b64BitsAddExpr : Expr :=
  .cast IntTy.i32 (.bin .add (some IntTy.i32) (.cast IntTy.i32 (.var 7))
    (.cast IntTy.i32 (.const (.int IntTy.i32 6))))
def b64BitsGe8 : Expr :=
  .bin .ge (some IntTy.i32) (.var 7) (.const (.int IntTy.i32 8))
def b64BitsSubExpr : Expr :=
  .cast IntTy.i32 (.bin .sub (some IntTy.i32) (.cast IntTy.i32 (.var 7))
    (.cast IntTy.i32 (.const (.int IntTy.i32 8))))
def b64OutFullCond : Expr := .bin .lt (some IntTy.u64) (.var 5) (.var 3)
def b64ShrExpr : Expr := .bin .shr (some IntTy.u32) (.var 6) (.var 7)
def b64BandExpr : Expr :=
  .bin .band (some IntTy.u32) b64ShrExpr (.const (.int IntTy.u32 255))
def b64StoreExpr : Stmt :=
  .store (Ty.int IntTy.u8) (.index (.var 2) (.var 5) 1) (.cast IntTy.u8 b64BandExpr)
def b64IncJExpr : Expr :=
  .cast IntTy.u64 (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var 5))
    (.cast IntTy.u64 (.cast IntTy.u64 (.const (.int IntTy.u32 1)))))
def b64IncIExpr : Expr :=
  .cast IntTy.u64 (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var 4))
    (.const (.int IntTy.u64 1)))

def b64LoopBody : Stmt :=
  .ite b64LoopCond
    (.seq (.set 8 (.call 14 [b64LoadChar]))
      (.seq (.ite b64ValNeg .cont .skip)
        (.seq (.set 6 b64AccumExpr)
          (.seq (.set 7 b64BitsAddExpr)
            (.ite b64BitsGe8
              (.seq (.set 7 b64BitsSubExpr)
                (.seq (.ite b64OutFullCond b64StoreExpr .skip)
                  (.set 5 b64IncJExpr)))
              .skip)))))
    .brk

def b64LoopStmt : Stmt := .loop b64LoopBody (.set 4 b64IncIExpr)

theorem b64_loop_eq : Gen.tg3__b64_decode_into_loop0 = b64LoopStmt := rfl

theorem evalCast_u8_i8_byte (n : Nat) (hn : n < 256) :
    evalCast IntTy.u8 (.int IntTy.i8 n) = .ok (.int IntTy.u8 n) := by
  have hi : IntTy.toInt IntTy.i8 n =
      if 128 ≤ n then (n : Int) - 256 else (n : Int) := by
    simp only [IntTy.toInt, IntTy.i8, IntTy.modulus]
    rw [show (2 ^ (8 - 1) : Nat) = 128 by decide]
    by_cases h : 128 ≤ n
    · have h1 : True ∧ n ≥ 128 := ⟨trivial, h⟩
      simp [h, h1]
    · have h1 : ¬ (True ∧ n ≥ 128) := by omega
      simp [h, h1]
  have hw : IntTy.wrap IntTy.u8 (IntTy.toInt IntTy.i8 n) = n := by
    rw [hi]
    by_cases h : 128 ≤ n
    · simp only [h, if_true, IntTy.wrap, IntTy.u8, IntTy.modulus]
      rw [show (2 ^ 8 : Nat) = 256 by decide]
      change (((n : Int) - 256) % (256 : Int)).toNat = n
      have heq : ((n : Int) - 256) = (n : Int) + (-1) * (256 : Int) := by omega
      rw [heq, Int.add_mul_emod_self_right (n : Int) (-1) (256 : Int),
        Int.emod_eq_of_lt (by omega) (by omega)]
      simp
    · simp only [h, if_false, IntTy.wrap, IntTy.u8, IntTy.modulus]
      rw [show (2 ^ 8 : Nat) = 256 by decide]
      change ((n : Int) % (256 : Int)).toNat = n
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      simp
  have hev : evalCast IntTy.u8 (.int IntTy.i8 n) =
      .ok (.int IntTy.u8 (IntTy.wrap IntTy.u8 (IntTy.toInt IntTy.i8 n))) := by
    simp [evalCast, IntTy.i8]
  rw [hev, hw]

theorem evB64LoadChar (loc : Locals) (m : Mem) (ro : Bool) (ib inOff : Nat)
    (inblk : Block) (i : Nat) (c : UInt8)
    (h0 : loc 0 = some (.ptr ib inOff)) (h4 : loc 4 = some (.int IntTy.u64 i))
    (hm : m ib = some inblk) (hin : inOff + i < inblk.length)
    (hbyte : inblk[inOff + i]? = some c) :
    EvE Gen.prog ⟨loc, m, ro⟩ b64LoadChar (.int IntTy.u8 c.toNat) := by
  have hbase : EvE Gen.prog ⟨loc, m, ro⟩ (.var 0) (.ptr ib inOff) := EvE.var h0
  have hidx : EvE Gen.prog ⟨loc, m, ro⟩ (.var 4) (.int IntTy.u64 i) := EvE.var h4
  have hptr : EvE Gen.prog ⟨loc, m, ro⟩
      (.index (.var 0) (.var 4) 1) (.ptr ib (inOff + i)) := by
    refine EvE.index hbase hidx ?_
    simp [IntTy.u64, ptrAddN, hm, Nat.mul_one, show inOff + i ≤ inblk.length by omega]
  have hld : EvE Gen.prog ⟨loc, m, ro⟩
      (.load (Ty.int IntTy.i8) (.index (.var 0) (.var 4) 1))
      (.int IntTy.i8 c.toNat) :=
    EvE.load hptr (load_i8_byte m ib inblk (inOff + i) c hm (by omega) hbyte)
  exact EvE.cast hld (evalCast_u8_i8_byte c.toNat (UInt8.toNat_lt c))

theorem evB64CallChar (loc : Locals) (m : Mem) (ro : Bool) (ib inOff : Nat)
    (inblk : Block) (i : Nat) (c : UInt8)
    (h0 : loc 0 = some (.ptr ib inOff)) (h4 : loc 4 = some (.int IntTy.u64 i))
    (hm : m ib = some inblk) (hin : inOff + i < inblk.length)
    (hbyte : inblk[inOff + i]? = some c) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.call 14 [b64LoadChar]) (.int IntTy.i32 (GlTF.B64.charValueU c)) := by
  have hload := evB64LoadChar loc m ro ib inOff inblk i c h0 h4 hm hin hbyte
  have hargs : EvArgs Gen.prog ⟨loc, m, ro⟩ [b64LoadChar] [.int IntTy.u8 c.toNat] :=
    EvArgs.cons hload EvArgs.nil
  have hframe : frameLocals [0] [Val.int IntTy.u8 c.toNat] 0 =
      some (.int IntTy.u8 c.toNat) := by simp [frameLocals]
  have hbody := b64_decode_char_correct (frameLocals [0] [Val.int IntTy.u8 c.toNat])
    m true c.toNat hframe (UInt8.toNat_lt c)
  have hcv : GlTF.B64.charValueU (UInt8.ofNat c.toNat) = GlTF.B64.charValueU c := by
    rw [u8_ofNat_toNat c]
  rw [hcv] at hbody
  exact EvE.call (s' := ⟨frameLocals [0] [Val.int IntTy.u8 c.toNat], m, true⟩)
    hargs (by rfl) (by rfl) hbody

theorem evalCast_i32_i32_lt (v : Nat) (hv : v < 2147483648) :
    evalCast IntTy.i32 (.int IntTy.i32 v) = .ok (.int IntTy.i32 v) := by
  have hti : IntTy.toInt IntTy.i32 v = (v : Int) := by
    simp only [IntTy.toInt, IntTy.i32, IntTy.modulus]
    rw [show (2 ^ (32 - 1) : Nat) = 2147483648 by decide]
    have h : ¬ (True ∧ v ≥ 2147483648) := by omega
    simp [h]
  have hev : evalCast IntTy.i32 (.int IntTy.i32 v) =
      .ok (.int IntTy.i32 (IntTy.wrap IntTy.i32 (IntTy.toInt IntTy.i32 v))) := by
    simp [evalCast, IntTy.i32]
  rw [hev, hti]
  simp only [IntTy.wrap, IntTy.i32, IntTy.modulus]
  rw [show (2 ^ 32 : Nat) = 4294967296 by decide]
  change Res.ok (Val.int IntTy.i32 ((v : Int) % (4294967296 : Int)).toNat) =
    Res.ok (Val.int IntTy.i32 v)
  have hmod : ((v : Int) % (4294967296 : Int)).toNat = v := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    simp
  rw [hmod]

theorem evalCast_i32_const (c : Nat) (hc : c < 2147483648) :
    evalCast IntTy.i32 (.int IntTy.i32 c) = .ok (.int IntTy.i32 c) :=
  evalCast_i32_i32_lt c hc

private theorem b64shift {α} {f : Nat → Res α} {r : Res α} {K : Nat}
    (h : ∀ n, K ≤ n → f (n + 1) = r) : ∀ n, K + 1 ≤ n → f n = r := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact h m (by omega)

theorem ExS.cont : ExS p s .cont .cont s :=
  ⟨1, b64shift (K := 0) fun _ _ => rfl⟩

theorem ExS.seq_cont {a b s1} (ha : ExS p s a .cont s1) :
    ExS p s (.seq a b) .cont s1 := by
  obtain ⟨K1, h1⟩ := ha
  exact ⟨K1 + 1, b64shift fun n hn => by
    simp only [execStmt, h1 n (by omega), Res.bind_eq, Res.bind_ok]; rfl⟩

theorem b64_step_neg (st : GlTF.B64.St) (c : UInt8) (h : GlTF.B64.charValue c < 0) :
    GlTF.B64.step st c = st := by
  simp [GlTF.B64.step, h]

theorem b64_step_pos_lt (st : GlTF.B64.St) (c : UInt8)
    (h : ¬ GlTF.B64.charValue c < 0) (hlt : ¬ 8 ≤ st.bits + 6) :
    GlTF.B64.step st c =
      { accum := (st.accum * 64 + GlTF.B64.charValueU c) % 4294967296,
        bits := st.bits + 6, out := st.out } := by
  have hv := charValueU_valid c h
  simp [GlTF.B64.step, h, hv.2, hlt]

theorem b64_step_pos_ge (st : GlTF.B64.St) (c : UInt8)
    (h : ¬ GlTF.B64.charValue c < 0) (hge : 8 ≤ st.bits + 6) :
    GlTF.B64.step st c =
      { accum := (st.accum * 64 + GlTF.B64.charValueU c) % 4294967296,
        bits := st.bits + 6 - 8,
        out := st.out ++
          [(((st.accum * 64 + GlTF.B64.charValueU c) % 4294967296 /
            2 ^ (st.bits + 6 - 8)) % 256).toUInt8] } := by
  have hv := charValueU_valid c h
  simp [GlTF.B64.step, h, hv.2, hge]

theorem b64_step_inv (st : GlTF.B64.St) (c : UInt8)
    (ha : st.accum < 4294967296) (hb : st.bits < 8) :
    (GlTF.B64.step st c).accum < 4294967296 ∧ (GlTF.B64.step st c).bits < 8 := by
  by_cases hneg : GlTF.B64.charValue c < 0
  · rw [b64_step_neg st c hneg]; exact ⟨ha, hb⟩
  · by_cases hge : 8 ≤ st.bits + 6
    · rw [b64_step_pos_ge st c hneg hge]
      constructor
      · simpa using Nat.mod_lt (st.accum * 64 + GlTF.B64.charValueU c)
          (show 0 < 4294967296 by decide)
      · simp; omega
    · rw [b64_step_pos_lt st c hneg hge]
      constructor
      · simpa using Nat.mod_lt (st.accum * 64 + GlTF.B64.charValueU c)
          (show 0 < 4294967296 by decide)
      · simp; omega

theorem b64_step_outlen_le (st : GlTF.B64.St) (c : UInt8) :
    (GlTF.B64.step st c).out.length ≤ st.out.length + 1 := by
  by_cases hneg : GlTF.B64.charValue c < 0
  · rw [b64_step_neg st c hneg]; omega
  · by_cases hge : 8 ≤ st.bits + 6
    · rw [b64_step_pos_ge st c hneg hge]; simp
    · rw [b64_step_pos_lt st c hneg hge]; simp

theorem b64_accum_or (a v : Nat) (ha : a < 4294967296) (hv : v < 64) :
    (a * 64 % 4294967296) ||| v = (a * 64 + v) % 4294967296 := by
  have hmul : 67108864 * 64 = 4294967296 := by decide
  have h1 : a * 64 % 4294967296 = (a % 67108864) * 64 := by
    rw [← hmul, Nat.mul_mod_mul_right]
  have hr : a % 67108864 < 67108864 := Nat.mod_lt _ (by decide)
  have hlt : (a % 67108864) * 64 + v < 4294967296 := by omega
  rw [← Nat.mod_add_mod (a * 64) 4294967296 v, h1]
  rw [Nat.mod_eq_of_lt hlt]
  have hor : 2 ^ 6 * (a % 67108864) + v = 2 ^ 6 * (a % 67108864) ||| v :=
    Nat.two_pow_add_eq_or_of_lt hv _
  rw [show (2 ^ 6 : Nat) = 64 by decide] at hor
  rw [Nat.mul_comm 64 (a % 67108864)] at hor
  rw [← hor]

theorem evB64Accum (loc : Locals) (m : Mem) (ro : Bool) (a v : Nat)
    (ha : a < 4294967296) (hv : v < 64)
    (h6 : loc 6 = some (.int IntTy.u32 a))
    (h8 : loc 8 = some (.int IntTy.i32 v)) :
    EvE Gen.prog ⟨loc, m, ro⟩ b64AccumExpr
      (.int IntTy.u32 ((a * 64 + v) % 4294967296)) := by
  have hshift : EvE Gen.prog ⟨loc, m, ro⟩ b64ShiftExpr
      (.int IntTy.u32 (a * 64 % 4294967296)) :=
    EvE.bin (EvE.var h6) (EvE.const _) (evalBin_shl_u32_6 a ha)
  have hcast : EvE Gen.prog ⟨loc, m, ro⟩ (.cast IntTy.u32 (.var 8))
      (.int IntTy.u32 v) :=
    EvE.cast (EvE.var h8) (evalCast_u32_i32_lt v hv)
  have hbor := evalBin_bor_u32 (a * 64 % 4294967296) v
    (Nat.mod_lt _ (show 0 < 4294967296 by decide)) (by omega)
  rw [b64_accum_or a v ha hv] at hbor
  exact EvE.bin hshift hcast hbor

theorem evB64BitsAdd (loc : Locals) (m : Mem) (ro : Bool) (b : Nat)
    (hb : b < 8) (h7 : loc 7 = some (.int IntTy.i32 b)) :
    EvE Gen.prog ⟨loc, m, ro⟩ b64BitsAddExpr (.int IntTy.i32 (b + 6)) := by
  have h7c : EvE Gen.prog ⟨loc, m, ro⟩ (.cast IntTy.i32 (.var 7))
      (.int IntTy.i32 b) :=
    EvE.cast (EvE.var h7) (evalCast_i32_i32_lt b (by omega))
  have h6c : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.i32 (.const (.int IntTy.i32 6))) (.int IntTy.i32 6) :=
    EvE.cast (EvE.const _) (evalCast_i32_const 6 (by decide))
  have hadd := evAddI32 loc m ro b 6 (.cast IntTy.i32 (.var 7))
    (.cast IntTy.i32 (.const (.int IntTy.i32 6))) h7c h6c (by omega) (by omega)
    (by decide)
  exact EvE.cast hadd (evalCast_i32_i32_lt (b + 6) (by omega))

theorem evB64BitsSub (loc : Locals) (m : Mem) (ro : Bool) (b : Nat)
    (hb8 : 8 ≤ b) (hb : b < 14) (h7 : loc 7 = some (.int IntTy.i32 b)) :
    EvE Gen.prog ⟨loc, m, ro⟩ b64BitsSubExpr (.int IntTy.i32 (b - 8)) := by
  have h7c : EvE Gen.prog ⟨loc, m, ro⟩ (.cast IntTy.i32 (.var 7))
      (.int IntTy.i32 b) :=
    EvE.cast (EvE.var h7) (evalCast_i32_i32_lt b (by omega))
  have h8c : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.i32 (.const (.int IntTy.i32 8))) (.int IntTy.i32 8) :=
    EvE.cast (EvE.const _) (evalCast_i32_const 8 (by decide))
  have hsub := evSubI32 loc m ro b 8 (.cast IntTy.i32 (.var 7))
    (.cast IntTy.i32 (.const (.int IntTy.i32 8))) h7c h8c hb8 (by omega)
    (by decide)
  exact EvE.cast hsub (evalCast_i32_i32_lt (b - 8) (by omega))

theorem evB64IncI (loc : Locals) (m : Mem) (ro : Bool) (i : Nat)
    (hi : i < 18446744073709551615) (h4 : loc 4 = some (.int IntTy.u64 i)) :
    EvE Gen.prog ⟨loc, m, ro⟩ b64IncIExpr (.int IntTy.u64 (i + 1)) := by
  have h4c : EvE Gen.prog ⟨loc, m, ro⟩ (.cast IntTy.u64 (.var 4))
      (.int IntTy.u64 i) :=
    EvE.cast (EvE.var h4) (evalCast_u64_u64_lt i (by omega))
  have hone : EvE Gen.prog ⟨loc, m, ro⟩ (.const (.int IntTy.u64 1))
      (.int IntTy.u64 1) := EvE.const _
  have hadd0 := evalBin_add_u64_t3 i 1 (by omega) (by decide)
  have hmod : (i + 1) % 18446744073709551616 = i + 1 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hmod] at hadd0
  have hadd : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var 4))
        (.const (.int IntTy.u64 1))) (.int IntTy.u64 (i + 1)) :=
    EvE.bin h4c hone hadd0
  exact EvE.cast hadd (evalCast_u64_u64_lt (i + 1) (by omega))

theorem evB64IncJ (loc : Locals) (m : Mem) (ro : Bool) (j : Nat)
    (hj : j < 18446744073709551615) (h5 : loc 5 = some (.int IntTy.u64 j)) :
    EvE Gen.prog ⟨loc, m, ro⟩ b64IncJExpr (.int IntTy.u64 (j + 1)) := by
  have h5c : EvE Gen.prog ⟨loc, m, ro⟩ (.cast IntTy.u64 (.var 5))
      (.int IntTy.u64 j) :=
    EvE.cast (EvE.var h5) (evalCast_u64_u64_lt j (by omega))
  have hcast1 : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.u32 1))) (.int IntTy.u64 1) :=
    EvE.cast (EvE.const _) (evalCast_u64_u32_lt 1 (by decide))
  have hcast2 : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.cast IntTy.u64 (.const (.int IntTy.u32 1))))
      (.int IntTy.u64 1) :=
    EvE.cast hcast1 (evalCast_u64_u64_lt 1 (by decide))
  have hadd0 := evalBin_add_u64_t3 j 1 (by omega) (by decide)
  have hmod : (j + 1) % 18446744073709551616 = j + 1 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hmod] at hadd0
  have hadd : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var 5))
        (.cast IntTy.u64 (.cast IntTy.u64 (.const (.int IntTy.u32 1)))))
      (.int IntTy.u64 (j + 1)) :=
    EvE.bin h5c hcast2 hadd0
  exact EvE.cast hadd (evalCast_u64_u64_lt (j + 1) (by omega))

theorem evB64StoreAddr (loc : Locals) (m : Mem) (ro : Bool) (ob oo j : Nat)
    (blk : Block) (h2 : loc 2 = some (.ptr ob oo))
    (h5 : loc 5 = some (.int IntTy.u64 j)) (hm : m ob = some blk)
    (hlen : oo + j ≤ blk.length) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.index (.var 2) (.var 5) 1) (.ptr ob (oo + j)) := by
  refine EvE.index (EvE.var h2) (EvE.var h5) ?_
  simp [IntTy.u64, ptrAddN, hm, Nat.mul_one, hlen]

theorem evB64StoreVal (loc : Locals) (m : Mem) (ro : Bool) (a b : Nat)
    (ha : a < 4294967296) (hb : b < 32)
    (h6 : loc 6 = some (.int IntTy.u32 a))
    (h7 : loc 7 = some (.int IntTy.i32 b)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.cast IntTy.u8 b64BandExpr)
      (.int IntTy.u8 ((a / 2 ^ b) % 256)) := by
  have hshr : EvE Gen.prog ⟨loc, m, ro⟩ b64ShrExpr (.int IntTy.u32 (a / 2 ^ b)) :=
    EvE.bin (EvE.var h6) (EvE.var h7) (evalBin_shr_u32_i32 a b ha hb)
  have hband : EvE Gen.prog ⟨loc, m, ro⟩ b64BandExpr
      (.int IntTy.u32 ((a / 2 ^ b) % 256)) := by
    have hbval : EvE Gen.prog ⟨loc, m, ro⟩ (.const (.int IntTy.u32 255))
        (.int IntTy.u32 255) := EvE.const _
    have h := EvE.bin hshr hbval
      (evalBin_band_u32_255 (a / 2 ^ b) (by
        have := Nat.div_le_self a (2 ^ b); omega))
    simpa [b64_and255, b64BandExpr] using h
  have hdiv : (a / 2 ^ b) % 256 < 4294967296 := by
    have := Nat.mod_lt (a / 2 ^ b) (show 0 < 256 by decide); omega
  have hcast := EvE.cast hband (evalCast_u8_u32 ((a / 2 ^ b) % 256))
  simpa [Nat.mod_mod] using hcast

def B64Post (loc' : Locals) (m' m : Mem) (ib ob inOff oo outCap inputLen i : Nat)
    (outblk : Block) (st' : GlTF.B64.St) : Prop :=
  loc' 0 = some (.ptr ib inOff) ∧
  loc' 1 = some (.int IntTy.u64 inputLen) ∧
  loc' 2 = some (.ptr ob oo) ∧
  loc' 3 = some (.int IntTy.u64 outCap) ∧
  loc' 4 = some (.int IntTy.u64 i) ∧
  loc' 5 = some (.int IntTy.u64 st'.out.length) ∧
  loc' 6 = some (.int IntTy.u32 st'.accum) ∧
  loc' 7 = some (.int IntTy.i32 st'.bits) ∧
  m' = m.upd ob (splice outblk oo (st'.out.take outCap))

theorem b64BodyInvalid_exs
    (loc : Locals) (m : Mem) (ib ob inOff oo outCap inputLen i : Nat)
    (inblk outblk : Block) (st : GlTF.B64.St) (c : UInt8)
    (h0 : loc 0 = some (.ptr ib inOff))
    (h1 : loc 1 = some (.int IntTy.u64 inputLen))
    (h2 : loc 2 = some (.ptr ob oo))
    (h3 : loc 3 = some (.int IntTy.u64 outCap))
    (h4 : loc 4 = some (.int IntTy.u64 i))
    (h5 : loc 5 = some (.int IntTy.u64 st.out.length))
    (h6 : loc 6 = some (.int IntTy.u32 st.accum))
    (h7 : loc 7 = some (.int IntTy.i32 st.bits))
    (hm_in : m ib = some inblk) (hdisj : ib ≠ ob)
    (hinpos : inOff + i < inblk.length) (hbyte : inblk[inOff + i]? = some c)
    (hinLen_lt : inputLen < 18446744073709551616) (hi_lt : i < inputLen)
    (hneg : GlTF.B64.charValue c < 0) :
    let mcur := m.upd ob (splice outblk oo (st.out.take outCap))
    ∃ (o : Outcome) (loc' : Locals) (m' : Mem),
      o = .cont ∧
      ExS Gen.prog ⟨loc, mcur, false⟩ b64LoopBody o ⟨loc', m', false⟩ ∧
      B64Post loc' m' m ib ob inOff oo outCap inputLen i outblk (GlTF.B64.step st c) := by
  intro mcur
  have hmcur_in : mcur ib = some inblk := by
    simp [mcur, Mem.upd, hdisj, hm_in]
  have hcall := evB64CallChar loc mcur false ib inOff inblk i c h0 h4 hmcur_in
    (by omega) hbyte
  have hset8 : ExS Gen.prog ⟨loc, mcur, false⟩
      (.set 8 (.call 14 [b64LoadChar])) .normal
      ⟨loc.upd 8 (.int IntTy.i32 (GlTF.B64.charValueU c)), mcur, false⟩ :=
    ExS.set hcall
  let s1 : State := ⟨loc.upd 8 (.int IntTy.i32 (GlTF.B64.charValueU c)), mcur, false⟩
  have hcond1 : EvE Gen.prog s1 b64ValNeg
      (boolVal (decide (IntTy.toInt IntTy.i32 (GlTF.B64.charValueU c) < 0))) := by
    have hv : s1.locals 8 = some (.int IntTy.i32 (GlTF.B64.charValueU c)) := by
      simp [s1, Locals.upd]
    exact EvE.bin (EvE.var hv) (EvE.const _)
      (evalBin_lt_i32_zero (GlTF.B64.charValueU c) (charValueU_lt c))
  have hbtrue : decide (IntTy.toInt IntTy.i32 (GlTF.B64.charValueU c) < 0) = true :=
    decide_eq_true_eq.mpr ((charValueU_toInt_neg_iff c).mpr hneg)
  have hvalExp : truthy (boolVal (decide (IntTy.toInt IntTy.i32 (GlTF.B64.charValueU c) < 0)))
      = .ok true := by
    rw [truthy_boolVal]; exact congrArg Res.ok hbtrue
  have hitval : ExS Gen.prog s1 (.ite b64ValNeg .cont .skip) .cont s1 :=
    ExS.ite (bc := true) hcond1 hvalExp ExS.cont
  have hitseq : ExS Gen.prog s1
      (.seq (.ite b64ValNeg .cont .skip)
        (.seq (.set 6 b64AccumExpr)
          (.seq (.set 7 b64BitsAddExpr)
            (.ite b64BitsGe8
              (.seq (.set 7 b64BitsSubExpr)
                (.seq (.ite b64OutFullCond b64StoreExpr .skip) (.set 5 b64IncJExpr)))
              .skip)))) .cont s1 :=
    ExS.seq_cont hitval
  have hinner : ExS Gen.prog ⟨loc, mcur, false⟩
      (.seq (.set 8 (.call 14 [b64LoadChar]))
        (.seq (.ite b64ValNeg .cont .skip)
          (.seq (.set 6 b64AccumExpr)
            (.seq (.set 7 b64BitsAddExpr)
              (.ite b64BitsGe8
                (.seq (.set 7 b64BitsSubExpr)
                  (.seq (.ite b64OutFullCond b64StoreExpr .skip) (.set 5 b64IncJExpr)))
                .skip))))) .cont s1 :=
    ExS.seq hset8 hitseq
  have hloopcond : EvE Gen.prog ⟨loc, mcur, false⟩ b64LoopCond
      (boolVal (decide (i < inputLen))) := by
    exact EvE.bin (EvE.var h4) (EvE.var h1)
      (evalBin_lt_u64 i inputLen (by omega) hinLen_lt)
  have hctrue : decide (i < inputLen) = true := decide_eq_true_eq.mpr hi_lt
  have hloopExp : truthy (boolVal (decide (i < inputLen))) = .ok true := by
    rw [truthy_boolVal]; exact congrArg Res.ok hctrue
  have hbody : ExS Gen.prog ⟨loc, mcur, false⟩ b64LoopBody .cont s1 :=
    ExS.ite (bc := true) hloopcond hloopExp hinner
  have hstep_neg := b64_step_neg st c hneg
  refine ⟨.cont, loc.upd 8 (.int IntTy.i32 (GlTF.B64.charValueU c)), mcur, rfl, hbody, ?_⟩
  rw [hstep_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Locals.upd] using h0
  · simpa [Locals.upd] using h1
  · simpa [Locals.upd] using h2
  · simpa [Locals.upd] using h3
  · simpa [Locals.upd] using h4
  · simpa [Locals.upd] using h5
  · simpa [Locals.upd] using h6
  · simpa [Locals.upd] using h7
  · rfl

theorem b64BodyValid_exs
    (loc : Locals) (m : Mem) (ib ob inOff oo outCap inputLen i : Nat)
    (inblk outblk : Block) (st : GlTF.B64.St) (c : UInt8)
    (h0 : loc 0 = some (.ptr ib inOff))
    (h1 : loc 1 = some (.int IntTy.u64 inputLen))
    (h2 : loc 2 = some (.ptr ob oo))
    (h3 : loc 3 = some (.int IntTy.u64 outCap))
    (h4 : loc 4 = some (.int IntTy.u64 i))
    (h5 : loc 5 = some (.int IntTy.u64 st.out.length))
    (h6 : loc 6 = some (.int IntTy.u32 st.accum))
    (h7 : loc 7 = some (.int IntTy.i32 st.bits))
    (hm_in : m ib = some inblk) (hm_out : m ob = some outblk) (hdisj : ib ≠ ob)
    (hinpos : inOff + i < inblk.length) (hbyte : inblk[inOff + i]? = some c)
    (hcap : oo + outCap ≤ outblk.length)
    (hacc_lt : st.accum < 4294967296) (hbits_lt : st.bits < 8)
    (hi_lt : i < inputLen) (hinLen_lt : inputLen < 18446744073709551616)
    (houtCap_lt : outCap < 18446744073709551616)
    (hjl : st.out.length ≤ i)
    (hneg : ¬ GlTF.B64.charValue c < 0) :
    let mcur := m.upd ob (splice outblk oo (st.out.take outCap))
    ∃ (loc' : Locals) (m' : Mem),
      ExS Gen.prog ⟨loc, mcur, false⟩ b64LoopBody .normal ⟨loc', m', false⟩ ∧
      B64Post loc' m' m ib ob inOff oo outCap inputLen i outblk (GlTF.B64.step st c) := by
  intro mcur
  have hv := charValueU_valid c hneg
  have hvlt : GlTF.B64.charValueU c < 64 := hv.1
  have hwrap : GlTF.wrap32 (GlTF.B64.charValue c) = GlTF.B64.charValueU c := hv.2
  have hmcur_in : mcur ib = some inblk := by
    simp [mcur, Mem.upd, hdisj, hm_in]
  -- prefix: load/call character, then val < 0 test is false
  have hcall := evB64CallChar loc mcur false ib inOff inblk i c h0 h4 hmcur_in
    (by omega) hbyte
  have hset8 : ExS Gen.prog ⟨loc, mcur, false⟩
      (.set 8 (.call 14 [b64LoadChar])) .normal
      ⟨loc.upd 8 (.int IntTy.i32 (GlTF.B64.charValueU c)), mcur, false⟩ :=
    ExS.set hcall
  let s1 : State := ⟨loc.upd 8 (.int IntTy.i32 (GlTF.B64.charValueU c)), mcur, false⟩
  have hcond1 : EvE Gen.prog s1 b64ValNeg
      (boolVal (decide (IntTy.toInt IntTy.i32 (GlTF.B64.charValueU c) < 0))) := by
    have hv8 : s1.locals 8 = some (.int IntTy.i32 (GlTF.B64.charValueU c)) := by
      simp [s1, Locals.upd]
    exact EvE.bin (EvE.var hv8) (EvE.const _)
      (evalBin_lt_i32_zero (GlTF.B64.charValueU c) (charValueU_lt c))
  have hbfalse : decide (IntTy.toInt IntTy.i32 (GlTF.B64.charValueU c) < 0) = false :=
    decide_eq_false_iff_not.mpr (fun hp => hneg ((charValueU_toInt_neg_iff c).mp hp))
  have hvalExp : truthy (boolVal (decide (IntTy.toInt IntTy.i32 (GlTF.B64.charValueU c) < 0)))
      = .ok false := by
    rw [truthy_boolVal]; exact congrArg Res.ok hbfalse
  have hitval : ExS Gen.prog s1 (.ite b64ValNeg .cont .skip) .normal s1 :=
    ExS.ite (bc := false) hcond1 hvalExp ExS.skip
  -- set accum
  have h6s1 : s1.locals 6 = some (.int IntTy.u32 st.accum) := by
    simp [s1, Locals.upd, h6]
  have h8s1 : s1.locals 8 = some (.int IntTy.i32 (GlTF.B64.charValueU c)) := by
    simp [s1, Locals.upd]
  have haccEv : EvE Gen.prog s1 b64AccumExpr
      (.int IntTy.u32 ((st.accum * 64 + GlTF.B64.charValueU c) % 4294967296)) :=
    evB64Accum s1.locals mcur false st.accum (GlTF.B64.charValueU c)
      hacc_lt hvlt h6s1 h8s1
  have hset6 : ExS Gen.prog s1 (.set 6 b64AccumExpr) .normal
      ⟨s1.locals.upd 6 (.int IntTy.u32 ((st.accum * 64 + GlTF.B64.charValueU c) % 4294967296)),
       mcur, false⟩ :=
    ExS.set haccEv
  let s2 : State :=
    ⟨s1.locals.upd 6 (.int IntTy.u32 ((st.accum * 64 + GlTF.B64.charValueU c) % 4294967296)),
     mcur, false⟩
  -- set bits + 6
  have h7s2 : s2.locals 7 = some (.int IntTy.i32 st.bits) := by
    simp [s2, s1, Locals.upd, h7]
  have hbitsEv : EvE Gen.prog s2 b64BitsAddExpr (.int IntTy.i32 (st.bits + 6)) :=
    evB64BitsAdd s2.locals mcur false st.bits hbits_lt h7s2
  have hset7 : ExS Gen.prog s2 (.set 7 b64BitsAddExpr) .normal
      ⟨s2.locals.upd 7 (.int IntTy.i32 (st.bits + 6)), mcur, false⟩ :=
    ExS.set hbitsEv
  let s3 : State :=
    ⟨s2.locals.upd 7 (.int IntTy.i32 (st.bits + 6)), mcur, false⟩
  -- sequence combining prefix: set8, valneg, set6, set7
  have h7s3 : s3.locals 7 = some (.int IntTy.i32 (st.bits + 6)) := by
    simp [s3, Locals.upd]
  have hcond3 : EvE Gen.prog s3 b64BitsGe8
      (boolVal (decide (st.bits + 6 ≥ 8))) := by
    refine EvE.bin (EvE.var h7s3) (EvE.const _) ?_
    have hge := evalBin_ge_i32 (st.bits + 6) 8 (by omega) (by decide)
    simpa using hge
  have h6s3 : s3.locals 6 =
      some (.int IntTy.u32 ((st.accum * 64 + GlTF.B64.charValueU c) % 4294967296)) := by
    simp [s3, s2, s1, Locals.upd]
  have h5s3 : s3.locals 5 = some (.int IntTy.u64 st.out.length) := by
    simp [s3, s2, s1, Locals.upd, h5]
  have h2s3 : s3.locals 2 = some (.ptr ob oo) := by
    simp [s3, s2, s1, Locals.upd, h2]
  have h4s3 : s3.locals 4 = some (.int IntTy.u64 i) := by
    simp [s3, s2, s1, Locals.upd, h4]
  have h0s3 : s3.locals 0 = some (.ptr ib inOff) := by
    simp [s3, s2, s1, Locals.upd, h0]
  have h1s3 : s3.locals 1 = some (.int IntTy.u64 inputLen) := by
    simp [s3, s2, s1, Locals.upd, h1]
  have h3s3 : s3.locals 3 = some (.int IntTy.u64 outCap) := by
    simp [s3, s2, s1, Locals.upd, h3]
  have hloopcond : EvE Gen.prog ⟨loc, mcur, false⟩ b64LoopCond
      (boolVal (decide (i < inputLen))) := by
    exact EvE.bin (EvE.var h4) (EvE.var h1)
      (evalBin_lt_u64 i inputLen (by omega) hinLen_lt)
  have hctrue : decide (i < inputLen) = true := decide_eq_true_eq.mpr hi_lt
  have hloopExp : truthy (boolVal (decide (i < inputLen))) = .ok true := by
    rw [truthy_boolVal]; exact congrArg Res.ok hctrue
  by_cases hge : 8 ≤ st.bits + 6
  · -- bits after adding 6 are >= 8: emit a byte
    have hgeTrue : decide (st.bits + 6 ≥ 8) = true := decide_eq_true_eq.mpr hge
    have hgeExp : truthy (boolVal (decide (st.bits + 6 ≥ 8))) = .ok true := by
      rw [truthy_boolVal]; exact congrArg Res.ok hgeTrue
    have hsubEv : EvE Gen.prog s3 b64BitsSubExpr
        (.int IntTy.i32 (st.bits + 6 - 8)) :=
      evB64BitsSub s3.locals mcur false (st.bits + 6) hge (by omega) h7s3
    have hset7b : ExS Gen.prog s3 (.set 7 b64BitsSubExpr) .normal
        ⟨s3.locals.upd 7 (.int IntTy.i32 (st.bits + 6 - 8)), mcur, false⟩ :=
      ExS.set hsubEv
    let s4 : State :=
      ⟨s3.locals.upd 7 (.int IntTy.i32 (st.bits + 6 - 8)), mcur, false⟩
    have h5s4 : s4.locals 5 = some (.int IntTy.u64 st.out.length) := by
      simp [s4, h5s3]
    have h2s4 : s4.locals 2 = some (.ptr ob oo) := by
      simp [s4, h2s3]
    have h6s4 : s4.locals 6 =
        some (.int IntTy.u32 ((st.accum * 64 + GlTF.B64.charValueU c) % 4294967296)) := by
      simp [s4, h6s3]
    have h7s4 : s4.locals 7 = some (.int IntTy.i32 (st.bits + 6 - 8)) := by
      simp [s4, Locals.upd]
    have h0s4 : s4.locals 0 = some (.ptr ib inOff) := by simp [s4, h0s3]
    have h1s4 : s4.locals 1 = some (.int IntTy.u64 inputLen) := by simp [s4, h1s3]
    have h3s4 : s4.locals 3 = some (.int IntTy.u64 outCap) := by simp [s4, h3s3]
    have h4s4 : s4.locals 4 = some (.int IntTy.u64 i) := by simp [s4, h4s3]
    have hcondFull : EvE Gen.prog s4 b64OutFullCond
        (boolVal (decide (st.out.length < outCap))) := by
      refine EvE.bin (EvE.var h5s4) (EvE.var h3s4) ?_
      exact evalBin_lt_u64 st.out.length outCap (by omega) houtCap_lt
    have haccNew_lt : (st.accum * 64 + GlTF.B64.charValueU c) % 4294967296 < 4294967296 :=
      Nat.mod_lt _ (show 0 < 4294967296 by decide)
    have hbitsOut_lt : st.bits + 6 - 8 < 32 := by omega
    by_cases hfull : st.out.length < outCap
    · have hfullTrue : decide (st.out.length < outCap) = true :=
        decide_eq_true_eq.mpr hfull
      have hfullExp : truthy (boolVal (decide (st.out.length < outCap))) = .ok true := by
        rw [truthy_boolVal]; exact congrArg Res.ok hfullTrue
      -- store byte
      have hlenCur : (splice outblk oo (st.out.take outCap)).length = outblk.length :=
        splice_length outblk oo _ (by
          have := List.length_take_le outCap st.out
          omega)
      have hmcur_ob : mcur ob = some (splice outblk oo (st.out.take outCap)) := by
        simp [mcur, Mem.upd]
      have hoor : oo + st.out.length < (splice outblk oo (st.out.take outCap)).length := by
        rw [hlenCur]; omega
      have haddr := evB64StoreAddr s4.locals mcur false ob oo st.out.length
        (splice outblk oo (st.out.take outCap)) h2s4 h5s4 hmcur_ob (by omega)
      have hvalEv := evB64StoreVal s4.locals mcur false
        ((st.accum * 64 + GlTF.B64.charValueU c) % 4294967296)
        (st.bits + 6 - 8) haccNew_lt hbitsOut_lt h6s4 h7s4
      let byteN :=
        (((st.accum * 64 + GlTF.B64.charValueU c) % 4294967296) /
          2 ^ (st.bits + 6 - 8)) % 256
      have hvalEv' : EvE Gen.prog s4 (.cast IntTy.u8 b64BandExpr)
          (.int IntTy.u8 byteN) := by
        simpa [byteN] using hvalEv
      have hstoreEq :
          C.store mcur (.int IntTy.u8) (.ptr ob (oo + st.out.length))
            (.int IntTy.u8 byteN) =
          .ok (mcur.upd ob (splice (splice outblk oo (st.out.take outCap))
            (oo + st.out.length) [byteN.toUInt8])) :=
        store_byte mcur ob (oo + st.out.length)
          (splice outblk oo (st.out.take outCap)) hmcur_ob byteN (by omega)
          (by simpa [byteN] using Nat.mod_lt _ (show 0 < 256 by decide))
      have hstoreStmt : ExS Gen.prog s4 b64StoreExpr .normal
          ⟨s4.locals, mcur.upd ob (splice (splice outblk oo (st.out.take outCap))
            (oo + st.out.length) [byteN.toUInt8]), false⟩ :=
        ExS.store haddr hvalEv' (by rfl) hstoreEq
      have hiteFull : ExS Gen.prog s4 (.ite b64OutFullCond b64StoreExpr .skip) .normal
          ⟨s4.locals, mcur.upd ob (splice (splice outblk oo (st.out.take outCap))
            (oo + st.out.length) [byteN.toUInt8]), false⟩ :=
        ExS.ite (bc := true) hcondFull hfullExp hstoreStmt
      let mstored := mcur.upd ob (splice (splice outblk oo (st.out.take outCap))
        (oo + st.out.length) [byteN.toUInt8])
      let sStored : State := ⟨s4.locals, mstored, false⟩
      have hiteFull' : ExS Gen.prog s4 (.ite b64OutFullCond b64StoreExpr .skip)
          .normal sStored := hiteFull
      have hj_lt : st.out.length < 18446744073709551615 := by
        omega
      have hincEv : EvE Gen.prog sStored b64IncJExpr
          (.int IntTy.u64 (st.out.length + 1)) :=
        evB64IncJ sStored.locals mstored false st.out.length hj_lt h5s4
      have hset5 : ExS Gen.prog sStored (.set 5 b64IncJExpr) .normal
          ⟨sStored.locals.upd 5 (.int IntTy.u64 (st.out.length + 1)), mstored, false⟩ :=
        ExS.set hincEv
      let s5 : State :=
        ⟨sStored.locals.upd 5 (.int IntTy.u64 (st.out.length + 1)), mstored, false⟩
      have hbranch : ExS Gen.prog s3
          (.seq (.set 7 b64BitsSubExpr)
            (.seq (.ite b64OutFullCond b64StoreExpr .skip) (.set 5 b64IncJExpr)))
          .normal s5 :=
        ExS.seq hset7b (ExS.seq hiteFull' hset5)
      have hiteGe : ExS Gen.prog s3
          (.ite b64BitsGe8
            (.seq (.set 7 b64BitsSubExpr)
              (.seq (.ite b64OutFullCond b64StoreExpr .skip) (.set 5 b64IncJExpr)))
            .skip) .normal s5 :=
        ExS.ite (bc := true) hcond3 hgeExp hbranch
      -- assemble the whole body
      have hseq7 : ExS Gen.prog s2
          (.seq (.set 7 b64BitsAddExpr)
            (.ite b64BitsGe8
              (.seq (.set 7 b64BitsSubExpr)
                (.seq (.ite b64OutFullCond b64StoreExpr .skip) (.set 5 b64IncJExpr)))
              .skip)) .normal s5 :=
        ExS.seq hset7 hiteGe
      have hseq6 : ExS Gen.prog s1
          (.seq (.set 6 b64AccumExpr)
            (.seq (.set 7 b64BitsAddExpr)
              (.ite b64BitsGe8
                (.seq (.set 7 b64BitsSubExpr)
                  (.seq (.ite b64OutFullCond b64StoreExpr .skip) (.set 5 b64IncJExpr)))
                .skip))) .normal s5 :=
        ExS.seq hset6 hseq7
      have hseqVal : ExS Gen.prog s1
          (.seq (.ite b64ValNeg .cont .skip)
            (.seq (.set 6 b64AccumExpr)
              (.seq (.set 7 b64BitsAddExpr)
                (.ite b64BitsGe8
                  (.seq (.set 7 b64BitsSubExpr)
                    (.seq (.ite b64OutFullCond b64StoreExpr .skip) (.set 5 b64IncJExpr)))
                  .skip)))) .normal s5 :=
        ExS.seq hitval hseq6
      have hinner : ExS Gen.prog ⟨loc, mcur, false⟩
          (.seq (.set 8 (.call 14 [b64LoadChar]))
            (.seq (.ite b64ValNeg .cont .skip)
              (.seq (.set 6 b64AccumExpr)
                (.seq (.set 7 b64BitsAddExpr)
                  (.ite b64BitsGe8
                    (.seq (.set 7 b64BitsSubExpr)
                      (.seq (.ite b64OutFullCond b64StoreExpr .skip) (.set 5 b64IncJExpr)))
                    .skip))))) .normal s5 :=
        ExS.seq hset8 hseqVal
      have hbody : ExS Gen.prog ⟨loc, mcur, false⟩ b64LoopBody .normal s5 :=
        ExS.ite (bc := true) hloopcond hloopExp hinner
      rw [b64_step_pos_ge st c hneg hge]
      refine ⟨s5.locals, mstored, hbody, ?_⟩
      -- memory equality and locals
      have htake_eq : st.out.take outCap = st.out :=
        List.take_of_length_le (by omega)
      have happend_take : (st.out ++ [byteN.toUInt8]).take outCap =
          st.out ++ [byteN.toUInt8] := by
        apply List.take_of_length_le
        simp only [List.length_append, List.length_singleton]
        omega
      have hsplice_comb : splice (splice outblk oo st.out) (oo + st.out.length)
          [byteN.toUInt8] = splice outblk oo (st.out ++ [byteN.toUInt8]) := by
        rw [splice_append]
        simp only [List.length_append, List.length_singleton]
        omega
      have hmstored_eq : mstored =
          m.upd ob (splice outblk oo ((st.out ++ [byteN.toUInt8]).take outCap)) := by
        simp only [mstored, mcur, htake_eq, Mem.upd_upd, hsplice_comb, happend_take]
      have hpost : B64Post s5.locals mstored m ib ob inOff oo outCap inputLen i outblk
          { accum := (st.accum * 64 + GlTF.B64.charValueU c) % 4294967296,
            bits := st.bits + 6 - 8,
            out := st.out ++ [byteN.toUInt8] } := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmstored_eq⟩
        · -- local 0
          simp [s5, sStored, s4, s3, s2, s1, Locals.upd, h0]
        · simp [s5, sStored, s4, s3, s2, s1, Locals.upd, h1]
        · simp [s5, sStored, s4, s3, s2, s1, Locals.upd, h2]
        · simp [s5, sStored, s4, s3, s2, s1, Locals.upd, h3]
        · simp [s5, sStored, s4, s3, s2, s1, Locals.upd, h4]
        · simp [s5, sStored, s4, s3, s2, s1, Locals.upd, h5]
        · simp [s5, sStored, s4, s3, s2, s1, Locals.upd]
        · simp [s5, sStored, s4, s3, s2, s1, Locals.upd]
      simpa [byteN] using hpost
    · -- out is already full: skip the store
      have hfullFalse : decide (st.out.length < outCap) = false :=
        decide_eq_false_iff_not.mpr hfull
      have hfullExp : truthy (boolVal (decide (st.out.length < outCap))) = .ok false := by
        rw [truthy_boolVal]; exact congrArg Res.ok hfullFalse
      have hiteFull : ExS Gen.prog s4 (.ite b64OutFullCond b64StoreExpr .skip)
          .normal s4 :=
        ExS.ite (bc := false) hcondFull hfullExp ExS.skip
      have hj_lt : st.out.length < 18446744073709551615 := by
        omega
      have hincEv : EvE Gen.prog s4 b64IncJExpr
          (.int IntTy.u64 (st.out.length + 1)) :=
        evB64IncJ s4.locals mcur false st.out.length hj_lt h5s4
      have hset5 : ExS Gen.prog s4 (.set 5 b64IncJExpr) .normal
          ⟨s4.locals.upd 5 (.int IntTy.u64 (st.out.length + 1)), mcur, false⟩ :=
        ExS.set hincEv
      let s5 : State :=
        ⟨s4.locals.upd 5 (.int IntTy.u64 (st.out.length + 1)), mcur, false⟩
      have hbranch : ExS Gen.prog s3
          (.seq (.set 7 b64BitsSubExpr)
            (.seq (.ite b64OutFullCond b64StoreExpr .skip) (.set 5 b64IncJExpr)))
          .normal s5 :=
        ExS.seq hset7b (ExS.seq hiteFull hset5)
      have hiteGe : ExS Gen.prog s3
          (.ite b64BitsGe8
            (.seq (.set 7 b64BitsSubExpr)
              (.seq (.ite b64OutFullCond b64StoreExpr .skip) (.set 5 b64IncJExpr)))
            .skip) .normal s5 :=
        ExS.ite (bc := true) hcond3 hgeExp hbranch
      have hseq7 : ExS Gen.prog s2
          (.seq (.set 7 b64BitsAddExpr)
            (.ite b64BitsGe8
              (.seq (.set 7 b64BitsSubExpr)
                (.seq (.ite b64OutFullCond b64StoreExpr .skip) (.set 5 b64IncJExpr)))
              .skip)) .normal s5 :=
        ExS.seq hset7 hiteGe
      have hseq6 : ExS Gen.prog s1
          (.seq (.set 6 b64AccumExpr)
            (.seq (.set 7 b64BitsAddExpr)
              (.ite b64BitsGe8
                (.seq (.set 7 b64BitsSubExpr)
                  (.seq (.ite b64OutFullCond b64StoreExpr .skip) (.set 5 b64IncJExpr)))
                .skip))) .normal s5 :=
        ExS.seq hset6 hseq7
      have hseqVal : ExS Gen.prog s1
          (.seq (.ite b64ValNeg .cont .skip)
            (.seq (.set 6 b64AccumExpr)
              (.seq (.set 7 b64BitsAddExpr)
                (.ite b64BitsGe8
                  (.seq (.set 7 b64BitsSubExpr)
                    (.seq (.ite b64OutFullCond b64StoreExpr .skip) (.set 5 b64IncJExpr)))
                  .skip)))) .normal s5 :=
        ExS.seq hitval hseq6
      have hinner : ExS Gen.prog ⟨loc, mcur, false⟩
          (.seq (.set 8 (.call 14 [b64LoadChar]))
            (.seq (.ite b64ValNeg .cont .skip)
              (.seq (.set 6 b64AccumExpr)
                (.seq (.set 7 b64BitsAddExpr)
                  (.ite b64BitsGe8
                    (.seq (.set 7 b64BitsSubExpr)
                      (.seq (.ite b64OutFullCond b64StoreExpr .skip) (.set 5 b64IncJExpr)))
                    .skip))))) .normal s5 :=
        ExS.seq hset8 hseqVal
      have hbody : ExS Gen.prog ⟨loc, mcur, false⟩ b64LoopBody .normal s5 :=
        ExS.ite (bc := true) hloopcond hloopExp hinner
      rw [b64_step_pos_ge st c hneg hge]
      refine ⟨s5.locals, mcur, hbody, ?_⟩
      have htake_full : (st.out ++ [(((st.accum * 64 + GlTF.B64.charValueU c) % 4294967296 /
          2 ^ (st.bits + 6 - 8)) % 256).toUInt8]).take outCap = st.out.take outCap := by
        rw [List.take_append_of_le_length (by omega : outCap ≤ st.out.length)]
      have hpost : B64Post s5.locals mcur m ib ob inOff oo outCap inputLen i outblk
          { accum := (st.accum * 64 + GlTF.B64.charValueU c) % 4294967296,
            bits := st.bits + 6 - 8,
            out := st.out ++ [(((st.accum * 64 + GlTF.B64.charValueU c) % 4294967296 /
              2 ^ (st.bits + 6 - 8)) % 256).toUInt8] } := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [s5, s4, s3, s2, s1, Locals.upd, h0]
        · simp [s5, s4, s3, s2, s1, Locals.upd, h1]
        · simp [s5, s4, s3, s2, s1, Locals.upd, h2]
        · simp [s5, s4, s3, s2, s1, Locals.upd, h3]
        · simp [s5, s4, s3, s2, s1, Locals.upd, h4]
        · simp [s5, s4, s3, s2, s1, Locals.upd, h5]
        · simp [s5, s4, s3, s2, s1, Locals.upd]
        · simp [s5, s4, s3, s2, s1, Locals.upd]
        · simp only [mcur]
          rw [htake_full]
      exact hpost
  · -- bits after adding 6 are < 8: no byte emitted
    have hgeFalse : decide (st.bits + 6 ≥ 8) = false :=
      decide_eq_false_iff_not.mpr hge
    have hgeExp : truthy (boolVal (decide (st.bits + 6 ≥ 8))) = .ok false := by
      rw [truthy_boolVal]; exact congrArg Res.ok hgeFalse
    have hiteGe : ExS Gen.prog s3
        (.ite b64BitsGe8
          (.seq (.set 7 b64BitsSubExpr)
            (.seq (.ite b64OutFullCond b64StoreExpr .skip) (.set 5 b64IncJExpr)))
          .skip) .normal s3 :=
      ExS.ite (bc := false) hcond3 hgeExp ExS.skip
    have hseq7 : ExS Gen.prog s2
        (.seq (.set 7 b64BitsAddExpr)
          (.ite b64BitsGe8
            (.seq (.set 7 b64BitsSubExpr)
              (.seq (.ite b64OutFullCond b64StoreExpr .skip) (.set 5 b64IncJExpr)))
            .skip)) .normal s3 :=
      ExS.seq hset7 hiteGe
    have hseq6 : ExS Gen.prog s1
        (.seq (.set 6 b64AccumExpr)
          (.seq (.set 7 b64BitsAddExpr)
            (.ite b64BitsGe8
              (.seq (.set 7 b64BitsSubExpr)
                (.seq (.ite b64OutFullCond b64StoreExpr .skip) (.set 5 b64IncJExpr)))
              .skip))) .normal s3 :=
      ExS.seq hset6 hseq7
    have hseqVal : ExS Gen.prog s1
        (.seq (.ite b64ValNeg .cont .skip)
          (.seq (.set 6 b64AccumExpr)
            (.seq (.set 7 b64BitsAddExpr)
              (.ite b64BitsGe8
                (.seq (.set 7 b64BitsSubExpr)
                  (.seq (.ite b64OutFullCond b64StoreExpr .skip) (.set 5 b64IncJExpr)))
                .skip)))) .normal s3 :=
      ExS.seq hitval hseq6
    have hinner : ExS Gen.prog ⟨loc, mcur, false⟩
        (.seq (.set 8 (.call 14 [b64LoadChar]))
          (.seq (.ite b64ValNeg .cont .skip)
            (.seq (.set 6 b64AccumExpr)
              (.seq (.set 7 b64BitsAddExpr)
                (.ite b64BitsGe8
                  (.seq (.set 7 b64BitsSubExpr)
                    (.seq (.ite b64OutFullCond b64StoreExpr .skip) (.set 5 b64IncJExpr)))
                  .skip))))) .normal s3 :=
      ExS.seq hset8 hseqVal
    have hbody : ExS Gen.prog ⟨loc, mcur, false⟩ b64LoopBody .normal s3 :=
      ExS.ite (bc := true) hloopcond hloopExp hinner
    rw [b64_step_pos_lt st c hneg hge]
    refine ⟨s3.locals, mcur, hbody, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [s3, s2, s1, Locals.upd, h0]
    · simp [s3, s2, s1, Locals.upd, h1]
    · simp [s3, s2, s1, Locals.upd, h2]
    · simp [s3, s2, s1, Locals.upd, h3]
    · simp [s3, s2, s1, Locals.upd, h4]
    · simp [s3, s2, s1, Locals.upd, h5]
    · simp [s3, s2, s1, Locals.upd]
    · simp [s3, s2, s1, Locals.upd]
    · rfl

theorem getElem?_take_drop_slice {blk : Block} {o n : Nat} {xs : List UInt8}
    (h : List.take n (List.drop o blk) = xs) {k : Nat} (hk : k < n) :
    blk[o + k]? = xs[k]? := by
  have hg := congrArg (fun l => l[k]?) h
  simpa [List.getElem?_take, List.getElem?_drop, hk] using hg

theorem b64Body_exs
    (loc : Locals) (m : Mem) (ib ob inOff oo outCap inputLen i : Nat)
    (inblk outblk : Block) (st : GlTF.B64.St) (c : UInt8)
    (h0 : loc 0 = some (.ptr ib inOff))
    (h1 : loc 1 = some (.int IntTy.u64 inputLen))
    (h2 : loc 2 = some (.ptr ob oo))
    (h3 : loc 3 = some (.int IntTy.u64 outCap))
    (h4 : loc 4 = some (.int IntTy.u64 i))
    (h5 : loc 5 = some (.int IntTy.u64 st.out.length))
    (h6 : loc 6 = some (.int IntTy.u32 st.accum))
    (h7 : loc 7 = some (.int IntTy.i32 st.bits))
    (hm_in : m ib = some inblk) (hm_out : m ob = some outblk) (hdisj : ib ≠ ob)
    (hinpos : inOff + i < inblk.length) (hbyte : inblk[inOff + i]? = some c)
    (hcap : oo + outCap ≤ outblk.length)
    (hacc_lt : st.accum < 4294967296) (hbits_lt : st.bits < 8)
    (hi_lt : i < inputLen) (hinLen_lt : inputLen < 18446744073709551616)
    (houtCap_lt : outCap < 18446744073709551616)
    (hjl : st.out.length ≤ i) :
    let mcur := m.upd ob (splice outblk oo (st.out.take outCap))
    ∃ (o : Outcome) (loc' : Locals) (m' : Mem),
      (o = .normal ∨ o = .cont) ∧
      ExS Gen.prog ⟨loc, mcur, false⟩ b64LoopBody o ⟨loc', m', false⟩ ∧
      B64Post loc' m' m ib ob inOff oo outCap inputLen i outblk (GlTF.B64.step st c) := by
  intro mcur
  by_cases hneg : GlTF.B64.charValue c < 0
  · obtain ⟨o, loc', m', ho, hbody, hpost⟩ :=
      b64BodyInvalid_exs loc m ib ob inOff oo outCap inputLen i inblk outblk st c
        h0 h1 h2 h3 h4 h5 h6 h7 hm_in hdisj hinpos hbyte hinLen_lt hi_lt hneg
    exact ⟨o, loc', m', Or.inr ho, hbody, hpost⟩
  · obtain ⟨loc', m', hbody, hpost⟩ :=
      b64BodyValid_exs loc m ib ob inOff oo outCap inputLen i inblk outblk st c
        h0 h1 h2 h3 h4 h5 h6 h7 hm_in hm_out hdisj hinpos hbyte hcap
        hacc_lt hbits_lt hi_lt hinLen_lt houtCap_lt hjl hneg
    exact ⟨.normal, loc', m', Or.inl rfl, hbody, hpost⟩

theorem b64Loop_exs
    (base : Mem) (ib ob inOff oo outCap : Nat) (inblk outblk : Block)
    (input : List UInt8)
    (hm_in : base ib = some inblk) (hm_out : base ob = some outblk)
    (hdisj : ib ≠ ob)
    (hin_bound : inOff + input.length ≤ inblk.length)
    (hin_take : List.take input.length (List.drop inOff inblk) = input)
    (hin_lt : input.length < 18446744073709551616)
    (houtCap_lt : outCap < 18446744073709551616)
    (hcap : oo + outCap ≤ outblk.length) :
    ∀ (r : Nat) (k : Nat) (loc : Locals) (st : GlTF.B64.St),
      input.length - k = r → k ≤ input.length →
      st = (input.take k).foldl GlTF.B64.step {} →
      loc 0 = some (.ptr ib inOff) →
      loc 1 = some (.int IntTy.u64 input.length) →
      loc 2 = some (.ptr ob oo) →
      loc 3 = some (.int IntTy.u64 outCap) →
      loc 4 = some (.int IntTy.u64 k) →
      loc 5 = some (.int IntTy.u64 st.out.length) →
      loc 6 = some (.int IntTy.u32 st.accum) →
      loc 7 = some (.int IntTy.i32 st.bits) →
      st.accum < 4294967296 → st.bits < 8 → st.out.length ≤ k →
      ∃ (loc' : Locals) (m' : Mem),
        ExS Gen.prog
          ⟨loc, base.upd ob (splice outblk oo (st.out.take outCap)), false⟩
          b64LoopStmt .normal ⟨loc', m', false⟩ ∧
        loc' 5 = some (.int IntTy.u64 (GlTF.B64.decode input).length) ∧
        m' = base.upd ob (splice outblk oo ((GlTF.B64.decode input).take outCap)) := by
  intro r
  induction r with
  | zero =>
    intro k loc st hr hk hst h0 h1 h2 h3 h4 h5 h6 h7 hacc hbits hjl
    have hkeq : k = input.length := by omega
    subst k
    have htake : input.take input.length = input :=
      List.take_of_length_le (by omega)
    rw [htake] at hst
    have hstout : st.out = GlTF.B64.decode input := by
      rw [hst]; rfl
    let mcur := base.upd ob (splice outblk oo (st.out.take outCap))
    have hcond : EvE Gen.prog ⟨loc, mcur, false⟩ b64LoopCond
        (boolVal (decide (input.length < input.length))) := by
      exact EvE.bin (EvE.var h4) (EvE.var h1)
        (evalBin_lt_u64 input.length input.length (by omega) hin_lt)
    have hfalse : decide (input.length < input.length) = false := by simp
    have hExp : truthy (boolVal (decide (input.length < input.length))) = .ok false := by
      rw [truthy_boolVal]; exact congrArg Res.ok hfalse
    have hbrk : ExS Gen.prog ⟨loc, mcur, false⟩ b64LoopBody .brk
        ⟨loc, mcur, false⟩ :=
      ExS.ite (bc := false) hcond hExp ExS.brk
    have hloop : ExS Gen.prog ⟨loc, mcur, false⟩ b64LoopStmt .normal
        ⟨loc, mcur, false⟩ :=
      ExS.loop_brk (body := b64LoopBody) (step := .set 4 b64IncIExpr) hbrk
    refine ⟨loc, mcur, hloop, ?_, ?_⟩
    · rw [← hstout]; exact h5
    · simp [mcur, hstout]
  | succ r ih =>
    intro k loc st hr hk hst h0 h1 h2 h3 h4 h5 h6 h7 hacc hbits hjl
    have hklt : k < input.length := by omega
    let c : UInt8 := input[k]
    have hbyte : inblk[inOff + k]? = some c := by
      have hg := getElem?_take_drop_slice hin_take hklt
      have hsome : input[k]? = some c := by
        rw [List.getElem?_eq_getElem hklt]
      rw [hsome] at hg
      exact hg
    have hinpos : inOff + k < inblk.length := by omega
    obtain ⟨o, locB, mB, ho, hbody, hpost⟩ :=
      b64Body_exs loc base ib ob inOff oo outCap input.length k inblk outblk st c
        h0 h1 h2 h3 h4 h5 h6 h7 hm_in hm_out hdisj hinpos hbyte hcap
        hacc hbits hklt hin_lt houtCap_lt hjl
    rcases hpost with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hmB⟩
    have hk64 : k < 18446744073709551615 := by omega
    have hinc : EvE Gen.prog ⟨locB, mB, false⟩ b64IncIExpr
        (.int IntTy.u64 (k + 1)) :=
      evB64IncI locB mB false k hk64 hb4
    have hstep : ExS Gen.prog ⟨locB, mB, false⟩ (.set 4 b64IncIExpr) .normal
        ⟨locB.upd 4 (.int IntTy.u64 (k + 1)), mB, false⟩ :=
      ExS.set hinc
    have hst2 : GlTF.B64.step st c = (input.take (k + 1)).foldl GlTF.B64.step {} := by
      rw [hst, foldl_take_succ (f := GlTF.B64.step) input {} k hklt]
    have hinv := b64_step_inv st c hacc hbits
    have houtle := b64_step_outlen_le st c
    have hr' : input.length - (k + 1) = r := by omega
    have hk1le : k + 1 ≤ input.length := by omega
    have h0' : locB.upd 4 (.int IntTy.u64 (k + 1)) 0 = some (.ptr ib inOff) := by
      simpa [Locals.upd] using hb0
    have h1' : locB.upd 4 (.int IntTy.u64 (k + 1)) 1 =
        some (.int IntTy.u64 input.length) := by
      simpa [Locals.upd] using hb1
    have h2' : locB.upd 4 (.int IntTy.u64 (k + 1)) 2 = some (.ptr ob oo) := by
      simpa [Locals.upd] using hb2
    have h3' : locB.upd 4 (.int IntTy.u64 (k + 1)) 3 =
        some (.int IntTy.u64 outCap) := by
      simpa [Locals.upd] using hb3
    have h4' : locB.upd 4 (.int IntTy.u64 (k + 1)) 4 =
        some (.int IntTy.u64 (k + 1)) := by
      simp [Locals.upd]
    have h5' : locB.upd 4 (.int IntTy.u64 (k + 1)) 5 =
        some (.int IntTy.u64 (GlTF.B64.step st c).out.length) := by
      simpa [Locals.upd] using hb5
    have h6' : locB.upd 4 (.int IntTy.u64 (k + 1)) 6 =
        some (.int IntTy.u32 (GlTF.B64.step st c).accum) := by
      simpa [Locals.upd] using hb6
    have h7' : locB.upd 4 (.int IntTy.u64 (k + 1)) 7 =
        some (.int IntTy.i32 (GlTF.B64.step st c).bits) := by
      simpa [Locals.upd] using hb7
    have hjl' : (GlTF.B64.step st c).out.length ≤ k + 1 := by omega
    have htail := ih (k + 1) (locB.upd 4 (.int IntTy.u64 (k + 1)))
      (GlTF.B64.step st c) hr' hk1le hst2
      h0' h1' h2' h3' h4' h5' h6' h7' hinv.1 hinv.2 hjl'
    obtain ⟨locT, mT, hloopT, hlocT, hmT⟩ := htail
    rw [hmB] at hbody hstep
    refine ⟨locT, mT, ?_, hlocT, hmT⟩
    exact ExS.loop_next (body := b64LoopBody) (step := .set 4 b64IncIExpr)
      hbody ho hstep hloopT

theorem evalCast_u64_i32_zero :
    evalCast IntTy.u64 (.int IntTy.i32 0) = .ok (.int IntTy.u64 0) := by
  simp [evalCast, IntTy.u64, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]

theorem evalCast_u32_i32_zero :
    evalCast IntTy.u32 (.int IntTy.i32 0) = .ok (.int IntTy.u32 0) := by
  simp [evalCast, IntTy.u32, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]

theorem splice_nil (blk : Block) (o : Nat) : splice blk o [] = blk := by
  simp [splice, List.take_append_drop]

theorem b64_decode_into_correct
    (loc : Locals) (m : Mem) (ib ob inOff oo outCap : Nat) (inblk outblk : Block)
    (input : List UInt8)
    (h0 : loc 0 = some (.ptr ib inOff))
    (h1 : loc 1 = some (.int IntTy.u64 input.length))
    (h2 : loc 2 = some (.ptr ob oo))
    (h3 : loc 3 = some (.int IntTy.u64 outCap))
    (hm_in : m ib = some inblk) (hm_out : m ob = some outblk)
    (hdisj : ib ≠ ob)
    (hin_bound : inOff + input.length ≤ inblk.length)
    (hin_take : List.take input.length (List.drop inOff inblk) = input)
    (hin_lt : input.length < 18446744073709551616)
    (houtCap_lt : outCap < 18446744073709551616)
    (hcap : oo + outCap ≤ outblk.length) :
    ∃ s', ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3__b64_decode_into.body
      (.ret (some (.int IntTy.u64 (GlTF.B64.decode input).length))) s' ∧
      s'.mem = m.upd ob (splice outblk oo ((GlTF.B64.decode input).take outCap)) ∧
      s'.ro = false := by
  -- prologue: j = 0, accum = 0, bits = 0, i = 0
  have hset5 : ExS Gen.prog ⟨loc, m, false⟩
      (.set 5 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal
      ⟨loc.upd 5 (.int IntTy.u64 0), m, false⟩ :=
    ExS.set (EvE.cast (EvE.const _) evalCast_u64_i32_zero)
  let lA := loc.upd 5 (.int IntTy.u64 0)
  let sA : State := ⟨lA, m, false⟩
  have hset5' : ExS Gen.prog ⟨loc, m, false⟩
      (.set 5 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal sA := hset5
  have hset6 : ExS Gen.prog sA
      (.set 6 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) .normal
      ⟨lA.upd 6 (.int IntTy.u32 0), m, false⟩ :=
    ExS.set (EvE.cast (EvE.const _) evalCast_u32_i32_zero)
  let lB := lA.upd 6 (.int IntTy.u32 0)
  let sB : State := ⟨lB, m, false⟩
  have hset6' : ExS Gen.prog sA
      (.set 6 (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) .normal sB := hset6
  have hset7 : ExS Gen.prog sB
      (.set 7 (.const (.int IntTy.i32 0))) .normal
      ⟨lB.upd 7 (.int IntTy.i32 0), m, false⟩ :=
    ExS.set (EvE.const _)
  let lC := lB.upd 7 (.int IntTy.i32 0)
  let sC : State := ⟨lC, m, false⟩
  have hset7' : ExS Gen.prog sB
      (.set 7 (.const (.int IntTy.i32 0))) .normal sC := hset7
  have hset4 : ExS Gen.prog sC
      (.set 4 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal
      ⟨lC.upd 4 (.int IntTy.u64 0), m, false⟩ :=
    ExS.set (EvE.cast (EvE.const _) evalCast_u64_i32_zero)
  let lD := lC.upd 4 (.int IntTy.u64 0)
  let sD : State := ⟨lD, m, false⟩
  have hset4' : ExS Gen.prog sC
      (.set 4 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal sD := hset4
  -- initial invariant for the loop
  have hD0 : lD 0 = some (.ptr ib inOff) := by
    simp [lD, lC, lB, lA, Locals.upd, h0]
  have hD1 : lD 1 = some (.int IntTy.u64 input.length) := by
    simp [lD, lC, lB, lA, Locals.upd, h1]
  have hD2 : lD 2 = some (.ptr ob oo) := by
    simp [lD, lC, lB, lA, Locals.upd, h2]
  have hD3 : lD 3 = some (.int IntTy.u64 outCap) := by
    simp [lD, lC, lB, lA, Locals.upd, h3]
  have hD4 : lD 4 = some (.int IntTy.u64 0) := by simp [lD, Locals.upd]
  have hD5 : lD 5 = some (.int IntTy.u64 (0 : Nat)) := by
    simp [lD, lC, lB, lA, Locals.upd]
  have hD6 : lD 6 = some (.int IntTy.u32 (0 : Nat)) := by
    simp [lD, lC, lB, lA, Locals.upd]
  have hD7 : lD 7 = some (.int IntTy.i32 (0 : Nat)) := by
    simp [lD, lC, lB, lA, Locals.upd]
  have hst0 : ({} : GlTF.B64.St) = (input.take 0).foldl GlTF.B64.step {} := by
    simp
  have hloop := b64Loop_exs m ib ob inOff oo outCap inblk outblk input
    hm_in hm_out hdisj hin_bound hin_take hin_lt houtCap_lt hcap
    input.length 0 lD {} rfl (Nat.zero_le _) hst0
    hD0 hD1 hD2 hD3 hD4 (by simpa using hD5) (by simpa using hD6)
    (by simpa using hD7) (by decide) (by decide) (by decide)
  obtain ⟨locT, mT, hloopT, hlocT5, hmT⟩ := hloop
  -- loop starts from memory m (m = m.upd ob outblk, splice ... [] = outblk)
  have hupd_eq : m = m.upd ob outblk := (Mem.upd_same_val m ob outblk hm_out).symm
  have hloopT' : ExS Gen.prog ⟨lD, m, false⟩ b64LoopStmt .normal
      ⟨locT, mT, false⟩ := by
    have htake0 : List.take outCap ({ } : GlTF.B64.St).out = [] := by simp
    have hmupd0 : m.upd ob outblk = m := Mem.upd_same_val m ob outblk hm_out
    have h1 : ExS Gen.prog
        ⟨lD, m.upd ob (splice outblk oo []), false⟩ b64LoopStmt .normal
        ⟨locT, mT, false⟩ := by simpa [htake0] using hloopT
    simpa [splice_nil, hmupd0] using h1
  have hret : ExS Gen.prog ⟨locT, mT, false⟩ (.ret (some (.var 5)))
      (.ret (some (.int IntTy.u64 (GlTF.B64.decode input).length)))
      ⟨locT, mT, false⟩ :=
    ExS.ret (EvE.var hlocT5)
  have hset4loop : ExS Gen.prog sC
      (.seq (.set 4 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) b64LoopStmt)
      .normal ⟨locT, mT, false⟩ :=
    ExS.seq hset4' hloopT'
  have hseq4ret : ExS Gen.prog sC
      (.seq (.seq (.set 4 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) b64LoopStmt)
        (.ret (some (.var 5))))
      (.ret (some (.int IntTy.u64 (GlTF.B64.decode input).length)))
      ⟨locT, mT, false⟩ :=
    ExS.seq hset4loop hret
  have hseq7 : ExS Gen.prog sB
      (.seq (.set 7 (.const (.int IntTy.i32 0)))
        (.seq (.seq (.set 4 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) b64LoopStmt)
          (.ret (some (.var 5)))))
      (.ret (some (.int IntTy.u64 (GlTF.B64.decode input).length)))
      ⟨locT, mT, false⟩ :=
    ExS.seq hset7' hseq4ret
  have hseq6 : ExS Gen.prog sA
      (.seq (.set 6 (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
        (.seq (.set 7 (.const (.int IntTy.i32 0)))
          (.seq (.seq (.set 4 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) b64LoopStmt)
            (.ret (some (.var 5))))))
      (.ret (some (.int IntTy.u64 (GlTF.B64.decode input).length)))
      ⟨locT, mT, false⟩ :=
    ExS.seq hset6' hseq7
  have hseq5 : ExS Gen.prog ⟨loc, m, false⟩
      (.seq (.set 5 (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
        (.seq (.set 6 (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
          (.seq (.set 7 (.const (.int IntTy.i32 0)))
            (.seq (.seq (.set 4 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) b64LoopStmt)
              (.ret (some (.var 5)))))))
      (.ret (some (.int IntTy.u64 (GlTF.B64.decode input).length)))
      ⟨locT, mT, false⟩ :=
    ExS.seq hset5' hseq6
  have hbody : ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3__b64_decode_into.body
      (.ret (some (.int IntTy.u64 (GlTF.B64.decode input).length)))
      ⟨locT, mT, false⟩ := by
    rw [← b64_loop_eq] at hseq5
    exact hseq5
  exact ⟨⟨locT, mT, false⟩, hbody, hmT, rfl⟩

end GlTF.C.Proofs
