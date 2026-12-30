import GlTF.C.Proofs.T5File
import GlTF.C.Proofs.T7Buffer
import GlTF.C.Proofs.T4StrBuf

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 2000000

def bufLength : Expr := .load (.int IntTy.u64) (.field (.var 0) 16)
def bufAtEnd : Expr := .index (.load .ptr (.field (.var 0) 8)) bufLength 1
def bufFinish (amount : Expr) : Stmt :=
  .seq (.store (.int IntTy.u64) (.field (.var 0) 16)
    (.cast IntTy.u64 (.bin .add (some IntTy.u64) (.cast IntTy.u64 bufLength)
      (.cast IntTy.u64 amount))))
    (.seq (.store (.int IntTy.i8) bufAtEnd (.cast IntTy.i8 (.const (.int IntTy.i32 0)))) rbRet1)

private theorem buffer_index {lc : Locals} {m : Mem} {b o d n : Nat} {blk bytes : Block}
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk)
    (hd : Fld blk (o+8) (ptrPack (.ptr d 0))) (hl : Fld blk (o+16) n)
    (hb : d < 4294967295) (hm' : m d = some bytes) (hi : n ≤ bytes.length) :
    EvE Gen.prog ⟨lc,m,false⟩ bufAtEnd (.ptr d n) := by
  have ha := evFieldShift (rr := false) (evVarAt h0) hm (off := 8) (by have := hd.1; omega)
  refine EvE.index (evLoadPtrK ha hm hd hb (by decide)) (evLoadU64Field h0 hm hl) ?_
  simp [IntTy.u64,ptrAddN,hm']; omega

def bufResult (m : Mem) (b o d n : Nat) (blk bytes : Block) : Mem :=
  (m.upd b (splice blk (o+16) (encodeLE 8 n))).upd d (splice bytes n [0])

private theorem buffer_finish {lc : Locals} {m : Mem} {b o d n k : Nat} {blk bytes : Block}
    {amount : Expr} (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk)
    (hd : Fld blk (o+8) (ptrPack (.ptr d 0))) (hl : Fld blk (o+16) n)
    (hb : d < 4294967295) (hm' : m d = some bytes) (hne : d ≠ b)
    (hk : EvE Gen.prog ⟨lc,m,false⟩ amount (.int IntTy.u64 k))
    (hi : n+k < bytes.length) (hn : n+k < 18446744073709551616) :
    ExS Gen.prog ⟨lc,m,false⟩ (bufFinish amount) (.ret (some (.int IntTy.i32 1)))
      ⟨lc,bufResult m b o d (n+k) blk bytes,false⟩ := by
  have hs := hl.1
  have he := aevCastU64 (aevAddU64
    (aevCastU64 (evLoadU64Field h0 hm hl) (by omega))
    (aevCastU64 hk (by omega)) (by omega) (by omega) hn) hn
  have ha := evFieldShift (rr := false) (evVarAt h0) hm (off := 16) (by omega)
  have hst := exsStoreU64At ha he rfl hm hs
  let t := splice blk (o+16) (encodeLE 8 (n+k))
  have ht : (m.upd b t) b = some t := by simp [Mem.upd]
  have ht' : (m.upd b t) d = some bytes := by simp [Mem.upd,hne,hm']
  have hd' : Fld t (o+8) (ptrPack (.ptr d 0)) :=
    Fld.splice_other hd (by rw [encodeLE_length]; omega) (.inl (by omega))
  have hl' : Fld t (o+16) (n+k) := Fld.splice_same hs hn
  have idx := buffer_index h0 ht hd' hl' hb ht' (by omega)
  have hz := ExS.store (ty := .int IntTy.i8) idx (EvE.cast (EvE.const _) evalCast_i8_i32_zero)
    rfl (store_i8_byte _ d (n+k) bytes ht' 0 hi (by decide))
  exact ExS.seq hst (ExS.seq hz (ExS.ret (EvE.const _)))

/-- Reserve may move the data block. The write then replaces the bytes at
    the previous end, stores the new length and terminates the result. -/
def AppendPost (m out : Mem) (b o len cap : Nat) (ptr : Val) (xs : Block) (r : Val) : Prop :=
  (r = .int IntTy.i32 0 ∧ out = m ∧ cap < len + xs.length + 1) ∨
  (r = .int IntTy.i32 1 ∧ ∃ mid blk d bytes nc,
    WriterBuffer mid b o blk (.ptr d 0) len nc ∧ mid d = some bytes ∧
    len + xs.length < nc ∧
    ((mid = m ∧ ptr = .ptr d 0 ∧ nc = cap) ∨
     (cap < nc ∧ BufferGrowPost m mid b (o+8) (o+24) ptr cap nc nc r)) ∧
    out = bufResult (mid.upd d (splice bytes len xs)) b o d (len+xs.length)
      blk (splice bytes len xs))

private theorem putc_body : Gen.tg3json__buf_putc.body =
    .seq (bufferReserveCall 2 (.bin .add (some IntTy.u64) bufLength
      (.cast IntTy.u64 (.const (.int IntTy.i32 2)))))
    (.seq (.ite (.un .lnot IntTy.i32 (.var 2)) rbRet0 .skip)
    (.seq (.store (.int IntTy.i8) bufAtEnd (.var 1))
      (bufFinish (.cast IntTy.u64 (.const (.int IntTy.i32 1)))))) := rfl

theorem buf_putc_correct {m : Mem} {b o len cap c : Nat} {blk : Block} {ptr : Val}
    (h : WriterBuffer m b o blk ptr len cap) (lc : Locals)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.int IntTy.i8 c))
    (hc : c < 256) (hn : len+2 < 18446744073709551616) :
    ∃ lf r out, ExS Gen.prog ⟨lc,m,false⟩ Gen.tg3json__buf_putc.body
      (.ret (some r)) ⟨lf,out,false⟩ ∧ AppendPost m out b o len cap ptr [c.toUInt8] r := by
  rw [putc_body]
  have he := aevAddU64 (evLoadU64Field (ro := false) h0 h.live h.length)
    (sbA_c64 _ 2 (by decide)) (by omega) (by decide) hn
  obtain ⟨r,mid,hcall,hpost⟩ := h.reserve 2 h0 he hn
  rcases hpost with ⟨rfl,rfl,hlt⟩ | ⟨rfl,p,t,nc,hw,hs,hg⟩
  · have h2 : (lc.upd 2 (.int IntTy.i32 0)) 2 = some (.int IntTy.i32 0) := by simp
    exact ⟨_,_,_,ExS.seq hcall (ExS.seq_ret (ExS.ite (bc := true)
      (EvE.un (EvE.var h2) rfl) (truthy_boolVal true) (ExS.ret (EvE.const _)))),
      Or.inl ⟨rfl,rfl,hlt⟩⟩
  rcases hw.storage with ⟨_,hz⟩ | ⟨d,bytes,rfl,hd,hm,hl,hbd,_⟩
  · omega
  let l := lc.upd 2 (.int IntTy.i32 1)
  have k0 : l 0 = some (.ptr b o) := by simp [l,h0]
  have k1 : l 1 = some (.int IntTy.i8 c) := by simp [l,h1]
  have k2 : l 2 = some (.int IntTy.i32 1) := by simp [l]
  have idx := buffer_index k0 hw.live hw.data hw.length (Nat.lt_trans hd (by decide)) hm (by omega)
  have st := ExS.store (ty := .int IntTy.i8) idx (evVarAt k1) rfl
    (store_i8_byte _ d len bytes hm c (by omega) hc)
  let u := splice bytes len [c.toUInt8]
  have hu : u.length = bytes.length := splice_length _ _ _ (by simp; omega)
  have ht : (mid.upd d u) b = some t := by simp [Mem.upd,hbd,hw.live]
  have hu' : (mid.upd d u) d = some u := by simp [Mem.upd]
  have fin := buffer_finish k0 ht hw.data hw.length (Nat.lt_trans hd (by decide)) hu' (Ne.symm hbd)
    (sbA_c64 _ 1 (by decide)) (by omega) (by omega)
  refine ⟨_,_,_,ExS.seq hcall (ExS.seq (ExS.ite (bc := false)
    (EvE.un (EvE.var k2) rfl) (truthy_boolVal false) ExS.skip) (ExS.seq st fin)),
    Or.inr ⟨rfl,mid,t,d,bytes,nc,hw,hm,hs,?_,rfl⟩⟩
  rcases hg with ⟨_,heq,hp,hc'⟩ | ⟨hlt,hpost⟩
  · exact Or.inl ⟨heq,hp.symm,hc'⟩
  · exact Or.inr ⟨by omega,hpost⟩

private theorem append_body : Gen.tg3json__buf_append.body =
    .seq (.ite (.bin .eq (some IntTy.u64) (.var 2)
      (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) rbRet1 .skip)
    (.seq (bufferReserveCall 3 (.bin .add (some IntTy.u64)
      (.bin .add (some IntTy.u64) bufLength (.var 2))
      (.cast IntTy.u64 (.const (.int IntTy.i32 1)))))
    (.seq (.ite (.un .lnot IntTy.i32 (.var 3)) rbRet0 .skip)
    (.seq (.memcpy bufAtEnd (.var 1) (.var 2)) (bufFinish (.var 2))))) := rfl

private theorem WriterBuffer.preserve_source {m mid : Mem} {b o len cap nc d x : Nat}
    {blk t src : Block} {ptr : Val}
    (h : WriterBuffer m b o blk ptr len cap)
    (hw : WriterBuffer mid b o t (.ptr d 0) len nc)
    (hx : m x = some src) (hxb : x ≠ b) (hxm : x ≠ allocMetaBlockId)
    (hxo : x ∉ reserveOldIds ptr)
    (hg : (mid = m ∧ ptr = .ptr d 0) ∨
      (cap < nc ∧ BufferGrowPost m mid b (o+8) (o+24) ptr cap nc nc (.int IntTy.i32 1))) :
    mid x = some src ∧ x ≠ d := by
    rcases hg with ⟨rfl,hp⟩ | ⟨hlt,hpost⟩
    · exact ⟨hx, by rw [hp] at hxo; simpa [reserveOldIds] using hxo⟩
    obtain ⟨nb,t',_,hb,hfresh,_,_,hf⟩ := h.grown hlt hw.bound hpost
    have he := hb.live
    rw [hw.live] at he
    cases he
    have hdn := (ptrPack_inj (by decide) (by decide) (World.Fld.inj hw.data hb.data)).1
    subst nb
    have hne : x ≠ d := by intro e; subst x; rw [hx] at hfresh; contradiction
    exact ⟨(hf x hxb hne hxo hxm).trans hx,hne⟩

/-- Nonempty append from a separate live source block. The source must
    survive reallocation of the destination. -/
theorem buf_append_correct {m : Mem} {b o len cap s off n : Nat} {blk src : Block} {ptr : Val}
    (h : WriterBuffer m b o blk ptr len cap) (lc : Locals)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.ptr s off))
    (h2 : lc 2 = some (.int IntTy.u64 n)) (hnz : n ≠ 0)
    (hsrc : m s = some src) (hsb : s ≠ b) (hsm : s ≠ allocMetaBlockId)
    (hso : s ∉ reserveOldIds ptr) (hsize : off+n ≤ src.length)
    (hn : len+n+1 < 18446744073709551616) :
    ∃ lf r out, ExS Gen.prog ⟨lc,m,false⟩ Gen.tg3json__buf_append.body
      (.ret (some r)) ⟨lf,out,false⟩ ∧
      AppendPost m out b o len cap ptr ((src.drop off).take n) r := by
  rw [append_body]
  let xs := (src.drop off).take n
  have hx : xs.length = n := by simp [xs]; omega
  have heq := EvE.bin (p := Gen.prog) (op := .eq) (t := some IntTy.u64)
    (EvE.var (s := ⟨lc,m,false⟩) (i := 2) h2)
    (sbA_c64 _ 0 (by decide)) (evalBin_eq_u64_lit n 0 (by omega) (by decide))
  have guard := ExS.ite (bc := false) (gcond' heq hnz) (truthy_boolVal false)
    (ExS.skip (s := ⟨lc,m,false⟩)) (a := rbRet1) (p := Gen.prog)
  have he := aevAddU64 (aevAddU64 (evLoadU64Field (ro := false) h0 h.live h.length)
    (evVarAt h2) (by omega) (by omega) (by omega))
    (sbA_c64 _ 1 (by decide)) (by omega) (by decide) hn
  obtain ⟨r,mid,hcall,hpost⟩ := h.reserve 3 h0 he hn
  rcases hpost with ⟨rfl,rfl,hlt⟩ | ⟨rfl,p,t,nc,hw,hs,hg⟩
  · have h3 : (lc.upd 3 (.int IntTy.i32 0)) 3 = some (.int IntTy.i32 0) := by simp
    exact ⟨_,_,_,ExS.seq guard (ExS.seq hcall (ExS.seq_ret (ExS.ite (bc := true)
      (EvE.un (EvE.var h3) rfl) (truthy_boolVal true) (ExS.ret (EvE.const _))))),
      Or.inl ⟨rfl,rfl,by change cap < len + xs.length + 1; rw [hx]; exact hlt⟩⟩
  rcases hw.storage with ⟨_,hz⟩ | ⟨d,bytes,rfl,hd,hm,hl,hbd,_⟩
  · omega
  have hkeep := h.preserve_source hw hsrc hsb hsm hso (by
    rcases hg with ⟨_,he,hp,_⟩ | ⟨hlt,post⟩
    · exact Or.inl ⟨he,hp.symm⟩
    · exact Or.inr ⟨by omega,post⟩)
  let l := lc.upd 3 (.int IntTy.i32 1)
  have k0 : l 0 = some (.ptr b o) := by simp [l,h0]
  have k1 : l 1 = some (.ptr s off) := by simp [l,h1]
  have k2 : l 2 = some (.int IntTy.u64 n) := by simp [l,h2]
  have k3 : l 3 = some (.int IntTy.i32 1) := by simp [l]
  have idx := buffer_index k0 hw.live hw.data hw.length (Nat.lt_trans hd (by decide)) hm (by omega)
  have hr : readBytes mid s off n = .ok xs := by
    simp only [readBytes,hkeep.1]; rw [ite_eq_left hsize]
  let u := splice bytes len xs
  have hmc : memcpyMem mid (.ptr d len) (.ptr s off) n = .ok (mid.upd d u) := by
    simp only [memcpyMem,Ne.symm hkeep.2,false_and,ite_false,hr]
    exact writeBytes_eq mid d len bytes hm xs (by omega)
  have st := ExS.memcpy idx (evVarAt k1) (evVarAt k2) rfl hmc
  have hu : u.length = bytes.length := splice_length _ _ _ (by omega)
  have ht : (mid.upd d u) b = some t := by simp [Mem.upd,hbd,hw.live]
  have hu' : (mid.upd d u) d = some u := by simp [Mem.upd]
  have fin := buffer_finish k0 ht hw.data hw.length (Nat.lt_trans hd (by decide)) hu' (Ne.symm hbd)
    (evVarAt k2) (by omega) (by omega)
  refine ⟨_,_,_,ExS.seq guard (ExS.seq hcall (ExS.seq (ExS.ite (bc := false)
    (EvE.un (EvE.var k3) rfl) (truthy_boolVal false) ExS.skip) (ExS.seq st fin))),
    Or.inr ⟨rfl,mid,t,d,bytes,nc,hw,hm,?_,?_,?_⟩⟩
  · change len + xs.length < nc; omega
  · rcases hg with ⟨_,heq,hp,hc'⟩ | ⟨hlt,hpost⟩
    · exact Or.inl ⟨heq,hp.symm,hc'⟩
    · exact Or.inr ⟨by omega,hpost⟩
  · dsimp [xs] at hx
    rw [hx]

/-- Interpret the content of a writer buffer, including its initial null state. -/
def BufferText (m : Mem) (ptr : Val) (text : Block) : Prop :=
  (ptr = .null ∧ text = []) ∨ ∃ d bytes, ptr = .ptr d 0 ∧ m d = some bytes ∧
    bytes.take text.length = text

private theorem buffer_text_reserved {m mid : Mem} {b o cap nc d : Nat}
    {blk bytes : Block} {ptr : Val} {text : Block}
    (h : WriterBuffer m b o blk ptr text.length cap) (ht : BufferText m ptr text)
    (hm : mid d = some bytes)
    (hg : (mid = m ∧ ptr = .ptr d 0 ∧ nc = cap) ∨
       (cap < nc ∧ BufferGrowPost m mid b (o+8) (o+24) ptr cap nc nc (.int IntTy.i32 1)))
    {t : Block} (hw : WriterBuffer mid b o t (.ptr d 0) text.length nc) :
    bytes.take text.length = text := by
  rcases ht with ⟨_,rfl⟩ | ⟨db,old,rfl,ho,ht⟩
  · simp
  rcases hg with ⟨rfl,he,_⟩ | ⟨hlt,hpost⟩
  · cases he
    rw [ho] at hm
    cases hm
    exact ht
  obtain ⟨nb,t',bs,hb,_,hbs,hcopy,_⟩ := h.grown hlt hw.bound hpost
  have he := hb.live
  rw [hw.live] at he
  cases he
  have hdn := (ptrPack_inj (by decide) (by decide) (World.Fld.inj hw.data hb.data)).1
  subst nb
  rw [hm] at hbs
  cases hbs
  rw [(hcopy db old rfl ho).2, List.take_append_of_le_length]
  · exact ht
  · have he := congrArg List.length ht
    rw [List.length_take] at he
    omega

/-- After either operation succeeds the next operation can use the same
    invariant. The text is exactly the concatenation with a trailing NUL. -/
theorem AppendPost.success {m out : Mem} {b o cap : Nat} {blk text xs : Block} {ptr : Val}
    (post : AppendPost m out b o text.length cap ptr xs (.int IntTy.i32 1))
    (h : WriterBuffer m b o blk ptr text.length cap) (ht : BufferText m ptr text) :
    ∃ t d nc bs, WriterBuffer out b o t (.ptr d 0) (text ++ xs).length nc ∧
      BufferText out (.ptr d 0) (text ++ xs) ∧ out d = some bs ∧
      bs.take ((text ++ xs).length+1) = text ++ xs ++ [0] := by
  rcases post with ⟨he,_⟩ | ⟨_,mid,t,d,bytes,nc,hw,hm,hs,hg,rfl⟩
  · contradiction
  have hpre := buffer_text_reserved h ht hm hg hw
  rcases hw.storage with ⟨he,_⟩ | ⟨db,old,he,hd,ho,hl,hbd,hmeta⟩
  · contradiction
  cases he
  rw [hm] at ho
  cases ho
  let n := text.length + xs.length
  let u := splice t (o+16) (encodeLE 8 n)
  let bs := splice bytes text.length (xs ++ [0])
  have hfit : text.length + xs.length + [(0 : UInt8)].length ≤ bytes.length := by simp; omega
  have hbs : bs.length = bytes.length := splice_length _ _ _ (by simp; omega)
  have hsz := hw.size
  have hul : u.length = t.length := splice_length _ _ _ (by rw [encodeLE_length]; omega)
  have hu : WriterBuffer (bufResult (mid.upd d (splice bytes text.length xs)) b o d n
      t (splice bytes text.length xs)) b o u (.ptr d 0) n nc := by
    refine ⟨by simp [bufResult,Mem.upd,hbd,u],hw.nonmeta,by omega,?_,?_,?_,?_,hw.bound,
      Nat.le_of_lt hs,Or.inr ⟨d,bs,rfl,hd,?_,by omega,hbd,hmeta⟩⟩
    · exact Fld.splice_other hw.parser (by rw [encodeLE_length]; omega) (.inl (by omega))
    · exact Fld.splice_other hw.data (by rw [encodeLE_length]; omega) (.inl (by omega))
    · exact Fld.splice_same (by omega) (Nat.lt_trans hs hw.bound)
    · exact Fld.splice_other hw.capacity (by rw [encodeLE_length]; omega)
        (.inr (by rw [encodeLE_length]; omega))
    · simp [bufResult, Mem.upd, n, splice_append _ _ _ _ hfit, bs]
  have htk : bs.take ((text ++ xs).length+1) = text ++ xs ++ [0] := by
    unfold bs splice
    rw [hpre, ← List.append_assoc]
    rw [show (text ++ xs).length+1 = (text ++ xs ++ [0]).length by simp [Nat.add_assoc], List.take_left]
  have hd' : bufResult (mid.upd d (splice bytes text.length xs)) b o d n t
      (splice bytes text.length xs) d = some bs := by
    simp [bufResult, Mem.upd, n, splice_append _ _ _ _ hfit, bs]
  refine ⟨u,d,nc,bs,by rw [List.length_append]; exact hu,
    Or.inr ⟨d,bs,rfl,hd',?_⟩,hd',htk⟩
  have hx := congrArg (List.take (text ++ xs).length) htk
  rw [List.take_take, List.take_left] at hx
  simpa using hx

/-- The zeroed scratch struct supplied by both stringify entry points. -/
theorem WriterBuffer.initial {m : Mem} {b : Nat}
    (hm : m b = some (List.replicate 32 0)) (hb : b ≠ allocMetaBlockId) :
    WriterBuffer m b 0 (List.replicate 32 0) .null 0 0 ∧ BufferText m .null [] := by
  exact ⟨⟨hm,hb,by decide,by unfold Fld; decide,by unfold Fld; decide,
    by unfold Fld; decide,by unfold Fld; decide,by decide,
    Nat.le_refl _,Or.inl ⟨rfl,rfl⟩⟩,Or.inl ⟨rfl,rfl⟩⟩

/-- In particular, every input block belonging to the tree survives
    an append, even if the backing allocation changes. -/
theorem AppendPost.frame {m out : Mem} {b o len cap x : Nat} {blk xs src : Block}
    {ptr r : Val} (post : AppendPost m out b o len cap ptr xs r)
    (h : WriterBuffer m b o blk ptr len cap)
    (hx : m x = some src) (hxb : x ≠ b) (hxm : x ≠ allocMetaBlockId)
    (hxo : x ∉ reserveOldIds ptr) : out x = some src := by
  rcases post with ⟨_,rfl,_⟩ | ⟨rfl,mid,t,d,bytes,nc,hw,_,_,hg,rfl⟩
  · exact hx
  have keep := h.preserve_source hw hx hxb hxm hxo (by
    rcases hg with ⟨he,hp,_⟩ | hg
    · exact Or.inl ⟨he,hp⟩
    · exact Or.inr hg)
  simp [bufResult,Mem.upd,keep.2,hxb,keep.1]

/-- An append never changes a caller stack block other than the buffer
    struct `b`, including its absent/present status. -/
theorem AppendPost.stack_frame {m out : Mem} {b o len cap x : Nat} {blk xs : Block}
    {ptr r : Val} (post : AppendPost m out b o len cap ptr xs r)
    (h : WriterBuffer m b o blk ptr len cap)
    (hlo : stackBlockBase ≤ x) (hhi : x < stackBlockBase + 65536) (hxb : x ≠ b) :
    out x = m x := by
  have hxmeta : x ≠ allocMetaBlockId := by
    unfold stackBlockBase allocMetaBlockId at *; omega
  have hxold : x ∉ reserveOldIds ptr := by
    rcases h.storage with ⟨hp,_⟩ | ⟨db,_,hp,hd,_,_,_,_⟩
    · simp [hp,reserveOldIds]
    · rw [hp]; simp [reserveOldIds]; omega
  rcases post with ⟨_,rfl,_⟩ | ⟨hr,mid,t,d,bytes,nc,hw,hm,_,hg,rfl⟩
  · rfl
  subst r
  have hd : d < stackBlockBase := by
    rcases hw.storage with ⟨hp,_⟩ | ⟨db,_,hp,hd,_,_,_,_⟩
    · cases hp
    · cases hp; exact hd
  have hxd : x ≠ d := by omega
  have hmd : mid x = m x := by
    rcases hg with ⟨hmeq,_,_⟩ | ⟨_,hgrow⟩
    · rw [hmeq]
    · rcases hgrow with ⟨hno,_⟩ | ⟨mid0,blk0,hno,hpp,hmidEq,hpost⟩
      · simp at hno
      · rcases hpost with ⟨hno,_⟩ | ⟨nb,newblk,hno,_,hnbLow,_,_,_,_,_,_,hframe⟩
        · simp at hno
        · have hxnb : x ≠ nb := by omega
          have hp0 := hframe x hxb hxnb hxold hxmeta
          rw [hmidEq]
          simp [Mem.upd, hxb, hp0]
  simp [bufResult, Mem.upd, hxb, hxd, hmd]

end GlTF.C.Proofs
