import GlTF.C.Proofs.T7DtoaInit
namespace GlTF.C.Proofs.DtoaDigits
open GlTF.C GlTF.Json
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def blank := List.replicate 740 (0 : UInt8)

theorem blank_body : BnBody blank 0 [] :=
  ⟨by simp [blank,bnStructSize],by decide,by simp,by simp⟩

theorem blank_zero {m : Mem} {b : Nat} (p : m b = some blank) : Num m b 0 :=
  ⟨[],⟨blank,p,⟨blank_body,by unfold Fld32; decide⟩,by simp [BnCanon]⟩,rfl⟩

variable {m : Mem} {l : Locals} {i b v : Nat} {blk : Block} {ws : List Nat} {arg : Expr}

theorem put_limb (ptr : l i = some (.ptr b 0)) (mem : m b = some blk)
    (body : BnBody blk 0 ws) (cap : ws.length < 2) (fit : v < 4294967296)
    (val : EvE Gen.prog ⟨l,m,false⟩ arg (.int IntTy.u32 v)) :
    ∃ out buf, ExS Gen.prog ⟨l,m,false⟩
      (.store (.int IntTy.u32) (.index (.field (.var i) 0) (.const (.int IntTy.i32 ws.length)) 4) arg)
      .normal ⟨l,out,false⟩ ∧ out b = some buf ∧ BnBody buf 0 (ws ++ [v]) ∧
      ∀ j, j ≠ b → out j = m j := by
  have size : 740 ≤ blk.length := body.1
  refine ⟨_,_,exsBnStoreLimb (evFieldPtr l m false i b 0 blk ptr mem 0 (by omega))
    (.const _) (by omega) val rfl mem (by omega),Mem.upd_same _ _ _,
    body.spliceLimbExtend (by unfold bnCapLimbs; omega) v fit,?_⟩
  exact fun j hj => Mem.upd_ne _ _ hj

theorem put_len (ptr : l i = some (.ptr b 0)) (mem : m b = some blk)
    (body : BnBody blk 0 ws) (canon : BnCanon ws)
    (val : EvE Gen.prog ⟨l,m,false⟩ arg (.int IntTy.i32 ws.length)) :
    ∃ out, ExS Gen.prog ⟨l,m,false⟩
      (.store (.int IntTy.i32) (.field (.var i) 736) arg)
      .normal ⟨l,out,false⟩ ∧ Num out b (bnVal ws) ∧ ∀ j, j ≠ b → out j = m j := by
  have size : 740 ≤ blk.length := body.1
  have len : ws.length ≤ 184 := body.2.1
  refine ⟨_,exsStoreI32At (evFieldPtr l m false i b 0 blk ptr mem 736 (by omega))
    val rfl mem (by omega),⟨ws,⟨_,Mem.upd_same _ _ _,⟨body.spliceLen,
      Fld32.splice_same size (by omega)⟩,canon⟩,rfl⟩,?_⟩
  exact fun j hj => Mem.upd_ne _ _ hj

theorem single_limb (ptr : l i = some (.ptr b 0)) (mem : m b = some blank)
    (pos : 0 < v) (fit : v < 4294967296)
    (val : EvE Gen.prog ⟨l,m,false⟩ arg (.int IntTy.u32 v)) :
    ∃ out, ExS Gen.prog ⟨l,m,false⟩
      (.seq (.store (.int IntTy.u32) (.index (.field (.var i) 0) (.const (.int IntTy.i32 0)) 4) arg)
        (.store (.int IntTy.i32) (.field (.var i) 736) (.const (.int IntTy.i32 1))))
      .normal ⟨l,out,false⟩ ∧ Num out b v ∧ ∀ j, j ≠ b → out j = m j := by
  obtain ⟨mid,buf,a,mm,h,f⟩ := put_limb ptr mem blank_body (by decide) fit val
  obtain ⟨out,t,z,fr⟩ := put_len ptr mm h (by simp [BnCanon]; omega) (.const _)
  exact ⟨out,ExS.seq a t,by simpa [bnVal] using z,fun j ne => (fr j ne).trans (f j ne)⟩

theorem store_rem (ptr : l 14 = some (.ptr b 0)) (mem : m b = some blank)
    (mant : l 4 = some (.int IntTy.u64 v)) (pos : 0 < v) (fit : v < 2^55) :
    ∃ out, Segment 16 19 l m l out ∧ Num out b v ∧ ∀ j, j ≠ b → out j = m j := by
  let low := v % 4294967296
  let high := v / 4294967296
  have a : low < 4294967296 := by unfold low; omega
  have t : high < 4294967296 := by unfold high; omega
  obtain ⟨m1,buf1,w1,p1,y,f1⟩ := put_limb ptr mem blank_body (by decide) a
    (EvE.cast (.var mant) (td_evalCast_u32_u64 v))
  obtain ⟨m2,buf2,w2,p2,z,f2⟩ := put_limb ptr p1 y (by simp) t
    (EvE.cast (EvE.bin (.var mant) (.const _) (td_evalBin_shr_u64 v 32 (by omega) (by decide)))
      (by simpa only [Nat.mod_eq_of_lt t] using td_evalCast_u32_u64 high : evalCast IntTy.u32 (.int IntTy.u64 high) = .ok (.int IntTy.u32 high)))
  change BnBody buf2 0 [low,high] at z
  have size : 740 ≤ buf2.length := z.1
  have load : EvE Gen.prog ⟨l,m2,false⟩ (.load (.int IntTy.u32)
      (.index (.field (.var 14) 0) (.const (.int IntTy.i32 1)) 4)) (.int IntTy.u32 high) :=
    evLoadU32Fld (evIndexI32_4 (evFieldPtr l m2 false 14 b 0 buf2 ptr p2 0 (by omega))
      (.const _) (by decide) p2 (by omega)) p2 (z.2.2.2 1 (by simp))
  have value : low + 4294967296*high = v := by unfold low high; omega
  let ws := if high = 0 then [low] else [low,high]
  have body : BnBody buf2 0 ws := by
    unfold ws; split
    · refine ⟨z.1,by simp [bnCapLimbs],?_,?_⟩
      · intro i hi; simp at hi; subst i; exact a
      · intro i hi; simp at hi; subst i; exact z.2.2.2 0 (by simp)
    · exact z
  have canon : BnCanon ws := by unfold ws; split <;> simp [BnCanon] <;> omega
  have eq : bnVal ws = v := by unfold ws; split <;> simp [bnVal] <;> omega
  have test : EvE Gen.prog ⟨l,m2,false⟩ (.cond (.load (.int IntTy.u32)
      (.index (.field (.var 14) 0) (.const (.int IntTy.i32 1)) 4))
      (.const (.int IntTy.i32 2)) (.const (.int IntTy.i32 1))) (.int IntTy.i32 ws.length) := by
    unfold ws; split
    · rename_i h
      exact EvE.cond (bc := false) load (by rw [h]; rfl) (.const _)
    · rename_i h
      exact EvE.cond (bc := true) load (by simp [truthy,h]) (.const _)
  obtain ⟨out,w3,res,f3⟩ := put_len ptr p2 body canon test
  rw [eq] at res
  refine ⟨out,?_,res,fun j ne => (f3 j ne).trans ((f2 j ne).trans (f1 j ne))⟩
  intro o st tail; exact ExS.seq w1 (ExS.seq w2 (ExS.seq w3 tail))

structure Fresh (b : Slots) (m : Mem) : Prop where
  r : m b.r = some blank
  d : m b.d = some blank
  h : m b.h = some blank
  g : m b.g = some blank

theorem store_exec {x : Binary64} {b : Slots} (finite : x.Finite) (p : 0 < significand x)
    (ptr : Ptrs b l) (fresh : Fresh b m)
    (mant : l 4 = some (.int IntTy.u64 (4*significand x)))
    (flag : l 6 = some (boolVal (asymmetric x))) :
    ∃ out, Segment 16 23 l m l out ∧ Work b out (4*significand x) 1 (margin x 1) 0 ∧
      Outside b m out := by
  have fit : 4*significand x < 2^55 := by
    have := finite.2; unfold significand; split <;> omega
  obtain ⟨m1,w1,y,f1⟩ := store_rem ptr.r fresh.r mant (by omega) fit
  obtain ⟨m2,w2,z,f2⟩ := single_limb (v := 1) ptr.d ((f1 _ b.sep.rd.symm).trans fresh.d)
    (by decide) (by decide) (EvE.cast (.const (.int IntTy.i32 1)) rfl)
  have cond : EvE Gen.prog ⟨l,m2,false⟩
      (.cond (.var 6) (.const (.int IntTy.u32 1)) (.const (.int IntTy.u32 2)))
      (.int IntTy.u32 (margin x 1)) := by
    unfold margin; rw [Nat.mul_one]
    cases h : asymmetric x <;> rw [h] at flag
    · exact EvE.cond (bc := false) (.var flag) rfl (.const _)
    · exact EvE.cond (bc := true) (.var flag) rfl (.const _)
  obtain ⟨out,w3,u,f3⟩ := single_limb ptr.h
    ((f2 _ b.sep.dh.symm).trans ((f1 _ b.sep.rh.symm).trans fresh.h))
    (by unfold margin; split <;> decide) (by unfold margin; split <;> decide) cond
  have fr : Outside b m out :=
    fun j a t v _ => (f3 j v).trans ((f2 j t).trans (f1 j a))
  have liftNum : ∀ {a c : Mem} {j n : Nat}, c j = a j → Num a j n → Num c j n := by
    rintro a c j n eq ⟨ws,⟨blk,mem,hf,hc⟩,val⟩
    exact ⟨ws,⟨blk,eq.trans mem,hf,hc⟩,val⟩
  refine ⟨out,?_,⟨liftNum ((f3 _ b.sep.rh).trans (f2 _ b.sep.rd)) y,
    liftNum (f3 _ b.sep.dh) z,u,blank_zero ?_⟩,fr⟩
  · obtain ⟨_,a,t⟩ := split_seq w2
    obtain ⟨_,j,k⟩ := split_seq w3
    intro o st tail
    exact w1 o st (ExS.seq a (ExS.seq t (ExS.seq j (ExS.seq k tail))))
  · rw [f3 _ b.sep.hg.symm,f2 _ b.sep.dg.symm,f1 _ b.sep.rg.symm,fresh.g]

end GlTF.C.Proofs.DtoaDigits
