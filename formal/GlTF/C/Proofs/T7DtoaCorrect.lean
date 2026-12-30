import GlTF.C.Proofs.T7DtoaDispatch

/-! Universal refinement of translated function 372. The caller may have
    live stack slots, a nonzero destination offset and unrelated blocks. -/
namespace GlTF.C.Proofs.DtoaDigits
open GlTF.C GlTF.Json GlTF.Write
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

variable {l : Locals} {m : Mem} {bits ob oo depth : Nat} {blk : Block}

theorem ordinary_exec {b : Slots} {db : Nat}
    (hb : bits < 2^64) (finite : (Binary64.ofBits bits).Finite)
    (p : 0 < significand (Binary64.ofBits bits))
    (dec : Decoded l bits ob oo) (ptr : Ptrs b l) (fresh : Fresh b m)
    (dest : m ob = some blk) (room : oo+64 ≤ blk.length)
    (buf : l 12 = some (.ptr db 0)) (tmp : m db = some (List.replicate 20 0))
    (outer : Apart b db ob) (inner : db ≠ b.r ∧ db ≠ b.d ∧ db ≠ b.h ∧ db ≠ b.g) :
    let token := finiteToken (Binary64.ofBits bits) finite p bits
    ∃ out mem extra,
      ExS Gen.prog ⟨l,m,false⟩ (skipStatements 11 Gen.tg3json__dtoa_c.body)
        (.ret (some (.ptr ob (oo+token.length)))) ⟨out,mem,false⟩ ∧
      mem ob = some (splice blk oo (token ++ extra)) ∧
      token.length + extra.length ≤ 49 ∧
      (∀ i, i ≠ ob → Apart b db i → mem i = m i) ∧ FmtOk token (Binary64.ofBits bits) := by
  intro token
  obtain ⟨l1,a,mant,e2,e10,f⟩ := arith_exec (m := m) finite p dec.exp dec.man
  have ptr1 : Ptrs b l1 := by
    rcases ptr with ⟨r,d,h,g⟩
    constructor <;> rw [f _ (by decide) (by decide) (by decide)] <;> assumption
  obtain ⟨m1,t,w,fr⟩ := store_exec finite p ptr1 fresh mant
    ((f 6 (by decide) (by decide) (by decide)).trans dec.flag)
  obtain ⟨lc,m2,_,u,y,e,keep,fr2⟩ := init_exec finite p ptr1 w e2 e10
  have frame := fr.trans fr2
  have pp := ptr1.keep keep
  have same : ∀ i, i ≠ 4 → i ≠ 8 → i ≠ 9 → lc i = l i :=
    fun i j k v => (keep i v).trans (f i j k v)
  obtain ⟨o,r,d,h,g⟩ := outer
  obtain ⟨dr,dd,dh,dg⟩ := inner
  obtain ⟨⟨_,rem,rv⟩,⟨_,den,dv⟩,⟨_,mar,hv⟩,⟨_,gap,_⟩⟩ := y
  have sign : decide (bits / 2^63 ≠ 0) = (Binary64.ofBits bits).sign := by
    simp only [Binary64.ofBits]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
  obtain ⟨out,mem,extra,run,written,sz,preserve,fmt⟩ :=
    core_exec finite p b.sep pp.r pp.d pp.h pp.g
      ((same 5 (by decide) (by decide) (by decide)).trans dec.parity)
      ((same 6 (by decide) (by decide) (by decide)).trans dec.flag)
      ((same 7 (by decide) (by decide) (by decide)).trans dec.coeff)
      ((same 10 (by decide) (by decide) (by decide)).trans dec.count)
      rem den mar gap ((same 1 (by decide) (by decide) (by decide)).trans dec.po)
      ((same 2 (by decide) (by decide) (by decide)).trans dec.pb)
      ((same 12 (by decide) (by decide) (by decide)).trans buf) hb sign o
      ((frame ob r d h g).trans dest) room ((frame db dr dd dh dg).trans tmp)
      ⟨r,g,h⟩ ⟨dr,dg,dh⟩ e dv rv hv
  refine ⟨out,mem,extra,a _ _ (t _ _ (u _ _ run)),written,sz,?_,?_⟩
  · rintro i ne ⟨a1,a2,a3,a4,a5⟩
    exact (preserve i ne a1 a2 a5 a4).trans (frame i a2 a3 a4 a5)
  · exact fmt

/-- The canonical token emitted for every finite binary64, including the
    special constant spellings for zero and exact plus/minus one. -/
noncomputable def finiteTokenAll (bits : Nat)
    (finite : (Binary64.ofBits bits).Finite) : Block :=
  if s : specialToken bits = [] then
    if hp : 0 < significand (Binary64.ofBits bits) then
      finiteToken (Binary64.ofBits bits) finite hp bits
    else []
  else specialToken bits

theorem dtoa_correct (arg : l 0 = some (.f64 bits)) (po : l 1 = some (.ptr ob oo))
    (hb : bits < 2^64) (finite : (Binary64.ofBits bits).Finite)
    (dest : m ob = some blk) (room : oo+64 ≤ blk.length)
    (stack : StackPrefix m depth) (slots : depth+5 ≤ 65536) :
    let token := finiteTokenAll bits finite
    ∃ out mem extra,
      ExS Gen.prog ⟨l,m,false⟩ Gen.tg3json__dtoa_c.body
        (.ret (some (.ptr ob (oo+token.length)))) ⟨out,mem,false⟩ ∧
      mem ob = some (splice blk oo (token ++ extra)) ∧
      token.length + extra.length ≤ 49 ∧
      (∀ i, i ≠ ob → Caller m i → mem i = m i) ∧ FmtOk token (Binary64.ofBits bits) := by
  intro token
  obtain ⟨l1,a,dec⟩ := decode_exec (m := m) arg po hb
  obtain ⟨l2,m2,b,db,t,d,ptr,fresh,buf,tmp,dr,dd,dh,dg,fr⟩ := alloc_exec stack slots dec
  obtain ⟨apart,eq⟩ := fr ob (.inr (by simp [dest]))
  obtain ⟨call,empty,special⟩ := dispatch_exec d hb (eq.trans dest) room
  rcases finite_dispatch hb finite with ⟨zero,p⟩|⟨nz,fmt⟩
  · obtain ⟨same,skip⟩ := empty zero
    rw [same] at call
    let lc := l2.upd 11 (.int IntTy.u64 (specialToken bits).length)
    have ptr' : Ptrs b lc := ⟨by simp [lc,ptr.r],by simp [lc,ptr.d],by simp [lc,ptr.h],by simp [lc,ptr.g]⟩
    have dec' : Decoded lc bits ob oo := d.keep (by intro i hi; simp [lc,show i ≠ 11 by omega])
    have htoken : token = finiteToken (Binary64.ofBits bits) finite p bits := by
      simp [token, finiteTokenAll, zero, p]
    rw [htoken]
    obtain ⟨out,mem,extra,run,written,sz,preserve,ok⟩ := ordinary_exec hb finite p
      dec' ptr' fresh (eq.trans dest) room (by simp [lc,buf]) tmp apart ⟨dr,dd,dh,dg⟩
    exact ⟨out,mem,extra,a _ _ (t _ _ (ExS.seq call (ExS.seq skip run))),written,sz,
      fun i ne live => (preserve i ne (fr i live).1).trans (fr i live).2,ok⟩
  · have hsp : token = specialToken bits := by simp [token, finiteTokenAll, nz]
    rw [hsp]
    refine ⟨_, _, [], a _ _ (t _ _ (ExS.seq call (ExS.seq_ret (special nz)))),
      by simp, by have := special_size bits; simp; omega, ?_, fmt⟩
    intro i ne live; rw [Mem.upd_ne _ _ ne]; exact (fr i live).2

end GlTF.C.Proofs.DtoaDigits
