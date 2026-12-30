import GlTF.C.Proofs.T7DtoaStore
namespace GlTF.C.Proofs.DtoaDigits
open GlTF.C GlTF.Json
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def signed (e : Int) := Val.int IntTy.i32 (IntTy.i32.wrap e)
variable {l : Locals} {m : Mem} {x : Binary64} {a b : Int}

private theorem signed_add (ha : -2147483648 ≤ a ∧ a < 2147483648)
    (hb : -2147483648 ≤ b ∧ b < 2147483648)
    (fit : -2147483648 ≤ a+b ∧ a+b < 2147483648) :
    evalBin .add (some IntTy.i32) (signed a) (signed b) = .ok (signed (a+b)) := by
  simp only [signed,evalBin,isPtr,Bool.and_false,Bool.false_eq_true,ite_false,
    evalBinInt,binInt,intOf,ite_true,Res.bind_eq,Res.bind_ok]
  change arith IntTy.i32 (IntTy.i32.toInt (IntTy.i32.wrap a) + IntTy.i32.toInt (IntTy.i32.wrap b)) = _
  rw [sx_i32_toInt_wrap a ha.1 ha.2,sx_i32_toInt_wrap b hb.1 hb.2]
  have ok := sx_inRange_i32 (a+b) fit.1 fit.2
  unfold arith
  simp only [show IntTy.i32.signed = true by rfl,ok,↓reduceIte]

private theorem signed_sub (ha : -2147483648 ≤ a ∧ a < 2147483648)
    (hb : -2147483648 ≤ b ∧ b < 2147483648)
    (fit : -2147483648 ≤ a-b ∧ a-b < 2147483648) :
    evalBin .sub (some IntTy.i32) (signed a) (signed b) = .ok (signed (a-b)) := by
  simp only [signed,evalBin,isPtr,Bool.and_false,Bool.false_eq_true,ite_false,
    evalBinInt,binInt,intOf,ite_true,Res.bind_eq,Res.bind_ok]
  change arith IntTy.i32 (IntTy.i32.toInt (IntTy.i32.wrap a) - IntTy.i32.toInt (IntTy.i32.wrap b)) = _
  rw [sx_i32_toInt_wrap a ha.1 ha.2,sx_i32_toInt_wrap b hb.1 hb.2]
  have ok := sx_inRange_i32 (a-b) fit.1 fit.2
  unfold arith
  simp only [show IntTy.i32.signed = true by rfl,ok,↓reduceIte]

private theorem signed_mul (ha : -2147483648 ≤ a ∧ a < 2147483648)
    (hb : -2147483648 ≤ b ∧ b < 2147483648)
    (fit : -2147483648 ≤ a*b ∧ a*b < 2147483648) :
    evalBin .mul (some IntTy.i32) (signed a) (signed b) = .ok (signed (a*b)) := by
  simp only [signed,evalBin,isPtr,Bool.and_false,Bool.false_eq_true,ite_false,
    evalBinInt,binInt,intOf,ite_true,Res.bind_eq,Res.bind_ok]
  change arith IntTy.i32 (IntTy.i32.toInt (IntTy.i32.wrap a) * IntTy.i32.toInt (IntTy.i32.wrap b)) = _
  rw [sx_i32_toInt_wrap a ha.1 ha.2,sx_i32_toInt_wrap b hb.1 hb.2]
  have ok := sx_inRange_i32 (a*b) fit.1 fit.2
  unfold arith
  simp only [show IntTy.i32.signed = true by rfl,ok,↓reduceIte]

private theorem signed_div (ha : -2147483648 ≤ a ∧ a < 2147483648)
    (hb : -2147483648 ≤ b ∧ b < 2147483648)
    (fit : -2147483648 ≤ a.tdiv b ∧ a.tdiv b < 2147483648) (nz : b ≠ 0) :
    evalBin .div (some IntTy.i32) (signed a) (signed b) = .ok (signed (a.tdiv b)) := by
  simp only [signed,evalBin,isPtr,Bool.and_false,Bool.false_eq_true,ite_false,
    evalBinInt,binInt,intOf,ite_true,Res.bind_eq,Res.bind_ok]
  change (if IntTy.i32.toInt (IntTy.i32.wrap b) = 0 then .ub else arith IntTy.i32 ((IntTy.i32.toInt (IntTy.i32.wrap a)).tdiv (IntTy.i32.toInt (IntTy.i32.wrap b)))) = _
  rw [sx_i32_toInt_wrap a ha.1 ha.2,sx_i32_toInt_wrap b hb.1 hb.2,ite_eq_right nz]
  have ok := sx_inRange_i32 (a.tdiv b) fit.1 fit.2
  unfold arith
  simp only [show IntTy.i32.signed = true by rfl,ok,↓reduceIte]

theorem set_mant (finite : x.Finite) (ex : l 3 = some (.int IntTy.i32 x.exp))
    (man : l 4 = some (.int IntTy.u64 x.mant)) :
    ∃ lc, ExS Gen.prog ⟨l,m,false⟩ (step 11) .normal ⟨lc,m,false⟩ ∧
      lc 4 = some (.int IntTy.u64 (significand x)) ∧ ∀ i, i ≠ 4 → lc i = l i := by
  by_cases zero : x.exp = 0
  · exact ⟨l,ExS.ite (bc := false) (.var ex) (by rw [zero]; rfl) ExS.skip,
      by simpa [significand,zero] using man,fun _ _ => rfl⟩
  have size := finite.2
  have bor := td_evalBin_bor_u64 x.mant (1*2^52) (by omega) (by decide)
  rw [Nat.or_comm,or_mul_pow_add 1 x.mant 52 size,Nat.one_mul] at bor
  refine ⟨l.upd 4 (.int IntTy.u64 (2^52+x.mant)),ExS.ite (bc := true) (.var ex)
    (by simp [truthy,zero]) (ExS.set (EvE.cast (EvE.bin
      (EvE.cast (.var man) (bnCast_u64_u64 _ (by omega))) (.cast
      (EvE.bin (.const _) (.const _) (evalBin_shl_u64_lt 1 52 (by decide) (by decide) (by decide))) rfl)
      bor) (bnCast_u64_u64 _ (by omega)))),by simp [significand,zero],?_⟩
  intro i j; simp [j]

theorem set_binary (finite : x.Finite) (ex : l 3 = some (.int IntTy.i32 x.exp)) :
    ExS Gen.prog ⟨l,m,false⟩ (step 12) .normal
      ⟨l.upd 8 (signed (binaryExp x+2)),m,false⟩ := by
  have bound := finite.1
  have sel : EvE Gen.prog ⟨l,m,false⟩ (.cond (.var 3) (.var 3) (.const (.int IntTy.i32 1)))
      (signed (max x.exp 1 : Nat)) := by
    by_cases zero : x.exp = 0
    · rw [zero] at ex ⊢; exact EvE.cond (bc := false) (.var ex) rfl (.const _)
    · rw [Nat.max_eq_left (by omega : x.exp ≥ 1)]
      unfold signed
      rw [sx_i32_wrap_small _ (by omega) (by omega),Int.toNat_natCast]
      exact EvE.cond (bc := true) (.var ex) (by simp [truthy,zero]) (.var ex)
  rw [show binaryExp x+2 = (max x.exp 1 : Nat) - (1023 : Int) - 52 by unfold binaryExp; omega]
  exact ExS.set (EvE.bin (EvE.bin sel (.const _)
    (signed_sub (a := (max x.exp 1 : Nat)) (b := 1023) (by omega) (by omega) (by omega))) (.const _)
    (signed_sub (b := 52) (by omega) (by omega) (by omega)))

theorem set_decimal (finite : x.Finite) (p : 0 < significand x)
    (mant : l 4 = some (.int IntTy.u64 (significand x))) (ex : l 8 = some (signed (binaryExp x+2))) :
    ExS Gen.prog ⟨l,m,false⟩ (step 13) .normal ⟨l.upd 9 (signed (decimalExp x)),m,false⟩ := by
  obtain ⟨lo,hi,bit,ld,ud⟩ := exp_range finite p
  have fit : significand x < 2^53 := by have := finite.2; unfold significand; split <;> omega
  obtain ⟨_,run,_,_⟩ := tg3json__bn_bitlen_u64_correct
    (frameLocals [0] [.int IntTy.u64 (significand x)]) m true (significand x) rfl (by omega)
  have size : EvE Gen.prog ⟨l,m,false⟩ (.call 92 [.var 4])
      (signed (↑(significand x).log2+1)) := by
    unfold signed
    rw [sx_i32_wrap_small _ (by omega) (by omega),show (↑(significand x).log2+(1:Int)).toNat =
      u64BitLen (significand x) by unfold u64BitLen; split <;> omega]
    exact EvE.call (vs := [.int IntTy.u64 (significand x)]) (fn := Gen.tg3json__bn_bitlen_u64)
      (.cons (.var mant) .nil) rfl rfl run
  have sum := EvE.bin (EvE.var ex) size (signed_add (by omega) (by omega) (by omega))
  have sub := EvE.bin sum (.const (.int IntTy.i32 1))
    (signed_sub (b := 1) (by omega) (by omega) (by omega))
  rw [show binaryExp x+2+((significand x).log2+1 : Int)-1 =
      binaryExp x+2+(significand x).log2 by omega] at sub
  have mul := EvE.bin sub (.const (.int IntTy.i32 30103))
    (signed_mul (b := 30103) (by omega) (by omega) (by omega))
  unfold decimalExp at ld ud
  exact ExS.set (EvE.bin mul (.const _) (signed_div (b := 100000)
    (by omega) (by omega) (by omega) (by decide)))

theorem arith_exec (finite : x.Finite) (p : 0 < significand x)
    (ex : l 3 = some (.int IntTy.i32 x.exp)) (man : l 4 = some (.int IntTy.u64 x.mant)) :
    ∃ lc, Segment 11 16 l m lc m ∧
      lc 4 = some (.int IntTy.u64 (4*significand x)) ∧
      lc 8 = some (signed (binaryExp x)) ∧ lc 9 = some (signed (decimalExp x)) ∧
      ∀ i, i ≠ 4 → i ≠ 8 → i ≠ 9 → lc i = l i := by
  obtain ⟨l1,a,y,f⟩ := set_mant (m := m) finite ex man
  have t := set_binary (m := m) finite ((f 3 (by decide)).trans ex)
  let l2 := l1.upd 8 (signed (binaryExp x+2))
  have u := set_decimal (l := l2) (m := m) finite p (by simp [l2,y]) (by simp [l2])
  let l3 := l2.upd 9 (signed (decimalExp x))
  have w : l3 4 = some (.int IntTy.u64 (significand x)) := by simp [l3,l2,y]
  have fit : significand x < 2^53 := by have := finite.2; unfold significand; split <;> omega
  let l4 := l3.upd 4 (.int IntTy.u64 (4*significand x))
  have sh := evalBin_shl_u64_lt (significand x) 2 (by omega) (by decide) (by omega)
  rw [Nat.mul_comm (significand x) (2^2)] at sh
  have shift : ExS Gen.prog ⟨l3,m,false⟩ (step 14) .normal ⟨l4,m,false⟩ :=
    ExS.set (EvE.cast (EvE.bin (EvE.cast (.var w) (bnCast_u64_u64 _ (by omega)))
      (.const _) sh) (bnCast_u64_u64 _ (by omega)))
  have e : l4 8 = some (signed (binaryExp x+2)) := by simp [l4,l3,l2]
  have lim := exp_range finite p
  have sub := signed_sub (a := binaryExp x+2) (b := 2) (by omega) (by omega) (by omega)
  rw [show binaryExp x+2-2 = binaryExp x by omega] at sub
  let lc := l4.upd 8 (signed (binaryExp x))
  have minus : ExS Gen.prog ⟨l4,m,false⟩ (step 15) .normal ⟨lc,m,false⟩ :=
    ExS.set (EvE.cast (EvE.bin
      (EvE.cast (.var e) (evalCast_i32_i32_u32 _ (sx_i32_wrap_lt _)))
      (EvE.cast (.const _) rfl) sub) (evalCast_i32_i32_u32 _ (sx_i32_wrap_lt _)))
  refine ⟨lc,?_,by simp [lc,l4],by simp [lc],by simp [lc,l4,l3],?_⟩
  · intro o st tail; exact ExS.seq a (ExS.seq t (ExS.seq u (ExS.seq shift (ExS.seq minus tail))))
  · intro i j k v; simp [lc,l4,l3,l2,j,k,v,f i j]

end GlTF.C.Proofs.DtoaDigits
