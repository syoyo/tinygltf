import GlTF.C.Proofs.T4TreeFrame
import GlTF.C.Proofs.T7Tree
import GlTF.C.Proofs.T5Lookup
import GlTF.C.Proofs.T4StrBuf

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 4000000

private def one : Expr := .cast IntTy.u64 (.const (.int IntTy.i32 1))
private def arrayReserve : Stmt := .call (some 2) 254
  [.field vfUnion 0, .const (.int IntTy.u64 24), .bin .add (some IntTy.u64) vfCountE one, vfCountE]
private def arrayMove : Stmt :=
  .seq (.call none 252 [.index vfItemsE vfCountE 24, .var 1])
    (.seq (.call none 102 [.var 1])
      (.seq (.store (.int IntTy.u64) (.field vfUnion 8)
        (.cast IntTy.u64 (.bin .add (some IntTy.u64)
          (.cast IntTy.u64 vfCountE) (.cast IntTy.u64 one)))) rbRet1))
private theorem array_body : Gen.tg3json_array_append_take.body =
    .seq (.ite (.lor (.lor (.un .lnot IntTy.i32 (.var 0)) (notType 5))
      (.un .lnot IntTy.i32 (.var 1))) rbRet0 .skip)
      (.seq arrayReserve (.seq (.ite (.un .lnot IntTy.i32 (.var 2)) rbRet0 .skip)
        arrayMove)) := rfl

/-- After reserve succeeds, copy the value cell, clear the source, then
    update the count. The source is a separate scratch value. -/
private theorem array_move (lc : Locals) (m : Mem) (b o s so d n : Nat)
    (blk src data : Block)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.ptr s so))
    (hm : m b = some blk) (hs : m s = some src) (hd : m d = some data)
    (hbs : b ≠ s) (hbd : b ≠ d) (hsd : s ≠ d) (hsm : s ≠ allocMetaBlockId)
    (hlen : o+24 ≤ blk.length) (hsrc : so+24 ≤ src.length)
    (hdata : 24*(n+1) ≤ data.length)
    (h8 : Fld blk (o+8) (ptrPack (.ptr d 0))) (h16 : Fld blk (o+16) n)
    (hdb : d < 4294967295) (hn : n+1 < 18446744073709551616) :
    let moved := m.upd d (splice data (24*n) ((src.drop so).take 24))
    let cleared := initValueMem moved s so src
    let out := cleared.upd b (splice blk (o+16) (encodeLE 8 (n+1)))
    ExS Gen.prog ⟨lc,m,false⟩ arrayMove (.ret (some (.int IntTy.i32 1)))
      ⟨lc,out,false⟩ ∧ ValAt out s so .null [] := by
  intro moved cleared out
  have hcount : EvE Gen.prog ⟨lc,m,false⟩ vfCountE (.int IntTy.u64 n) :=
    evLoadFld (evField8Chain (o := 8) h0 hm (by omega)) hm h16
  have hi : EvE Gen.prog ⟨lc,m,false⟩ (.index vfItemsE vfCountE 24) (.ptr d (24*n)) := by
    refine EvE.index (vfree_evItems h0 hm hlen h8 hdb) hcount ?_
    simp [IntTy.u64, ptrAddN, hd, show n * 24 ≤ data.length by omega, Nat.mul_comm]
  have hc := copy_value_raw_correct (frameLocals [0,1] [.ptr d (24*n),.ptr s so])
    m d (24*n) s so data src rfl rfl hd hs (by omega) hsrc (.inl (Ne.symm hsd))
  have call := ExS.call (f := 252) (fn := Gen.tg3json__copy_value_raw)
    (EvArgs.cons hi (EvArgs.cons (evVarAt h1) EvArgs.nil)) rfl rfl hc (Or.inl rfl)
  have hms : moved s = some src := by simp [moved,hsd,hs]
  have reset := init_value_call lc moved s so src (.var 1) (evVarAt h1) hms hsrc hsm
  have hmb : cleared b = some blk := by simp [cleared,initValueMem,moved,Mem.upd,hbs,hbd,hm]
  have ha := evField8Chain (rr := false) (o := 8) h0 hmb (by omega)
  have he := aevCastU64 (aevAddU64 (aevCastU64 (evLoadFld ha hmb h16) (by omega))
    (aevCastU64 (sbA_c64 _ 1 (by decide)) (by decide)) (by omega) (by decide) hn) hn
  have st := exsStoreU64At ha he rfl hmb hlen
  refine ⟨ExS.seq call (ExS.seq reset (ExS.seq st (ExS.ret (EvE.const _)))),?_⟩
  have hv := init_value_ValAt_null hms hsrc hsm
  cases hv with
  | null hcell hmeta hlen' hf =>
    exact ValAt.null (by simp [out,Ne.symm hbs]; exact hcell) hmeta hlen' hf

/-- A raw refinement. The incoming item and the array cell have distinct
    blocks, and neither aliases the array storage. -/
theorem array_append_take_raw (lc : Locals) (m : Mem) (b o s so n : Nat)
    (blk src : Block) (ptr : Val)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.ptr s so))
    (hm : m b = some blk) (hs : m s = some src)
    (hbs : b ≠ s) (hsm : s ≠ allocMetaBlockId) (hbm : b ≠ allocMetaBlockId)
    (hlen : o+24 ≤ blk.length) (hsrc : so+24 ≤ src.length)
    (ht : Fld32 blk o 5) (h8 : Fld blk (o+8) (ptrPack ptr)) (h16 : Fld blk (o+16) n)
    (hn : n+1 < 18446744073709551616) (hmul : 24*n < 18446744073709551616)
    (hold : (ptr = .null ∧ n = 0) ∨ ∃ d data, ptr = .ptr d 0 ∧ d < 4294967295 ∧
      m d = some data ∧ 24*n ≤ data.length ∧ b ≠ d ∧ d ≠ allocMetaBlockId)
    (hso : s ∉ reserveOldIds ptr) :
    ∃ lf r out, ExS Gen.prog ⟨lc,m,false⟩ Gen.tg3json_array_append_take.body
      (.ret (some r)) ⟨lf,out,false⟩ ∧
    ((r = .int IntTy.i32 0 ∧ out = m) ∨
     (r = .int IntTy.i32 1 ∧ ValAt out s so .null [] ∧
      ∃ mid d data nc, ReservePost m mid b (o+8) ptr (24*n) (24*nc) r ∧
        m d = none ∧ mid d = some data ∧ n+1 ≤ nc ∧ d < stackBlockBase ∧
        data.length = 24*nc ∧
        (∀ a old, ptr = .ptr a 0 → m a = some old → 24*n ≤ old.length →
          mid a = none ∧ data.take (24*n) = old.take (24*n)) ∧
        (∀ x, x ≠ b → x ≠ d → x ∉ reserveOldIds ptr → x ≠ allocMetaBlockId → mid x = m x) ∧
        let moved := mid.upd d (splice data (24*n) ((src.drop so).take 24))
        let t := splice blk (o+8) (encodeLE 8 (ptrPack (.ptr d 0)))
        out = (initValueMem moved s so src).upd b (splice t (o+16) (encodeLE 8 (n+1))))) := by
  rw [array_body]
  have htype : EvE Gen.prog ⟨lc,m,false⟩ (notType 5) (boolVal false) :=
    EvE.bin (EvE.cast (vfree_evType h0 hm hlen ht) (vfree_cast_u32_self _ ht.2.2))
      (EvE.cast (EvE.const _) (vfree_cast_u32_i32 5 (by decide)))
      (evalBin_ne_u32 5 5 (by decide) (by decide))
  have hg := ExS.ite (bc := false) (a := rbRet0)
    (EvE.lor_false (EvE.lor_false (evLnotPtr (evVarAt h0)) rfl htype (truthy_boolVal false))
      (truthy_boolVal false) (evLnotPtr (evVarAt h1)) (truthy_boolVal false))
    (truthy_boolVal false) ExS.skip
  have hcount : EvE Gen.prog ⟨lc,m,false⟩ vfCountE (.int IntTy.u64 n) :=
    evLoadFld (evField8Chain (o := 8) h0 hm (by omega)) hm h16
  have hadd := aevAddU64 hcount (sbA_c64 _ 1 (by decide)) (by omega) (by decide) hn
  have ha := EvArgs.cons (evField8Chain (o := 0) h0 hm (by omega))
    (EvArgs.cons (EvE.const (.int IntTy.u64 24)) (EvArgs.cons hadd (EvArgs.cons hcount EvArgs.nil)))
  let l := frameLocals [0,1,2,3] [.ptr b (o+8),.int IntTy.u64 24,.int IntTy.u64 (n+1),.int IntTy.u64 n]
  obtain ⟨_,r,nc,mid,hx,_,hnc,_,hp⟩ := reserve_bytes_grow_correct l m b (o+8) 24 (n+1)
    n blk ptr rfl rfl rfl rfl hm (by omega) h8 (by decide) hn (by omega) hmul
    (hold.imp_left And.left) hbm (by omega)
  have call := ExS.call_dst (d := 2) (f := 254) (fn := Gen.tg3json__reserve_bytes)
    ha rfl rfl hx
  have post := hp
  rcases hp with ⟨rfl,rfl⟩ | ⟨d,data,rfl,hfresh,low,_,hd,hl,_,hcopy,⟨t,hm',_,ht'⟩,hframe⟩
  · have h2 : (lc.upd 2 (.int IntTy.i32 0)) 2 = some (.int IntTy.i32 0) := by simp
    exact ⟨_,_,_,ExS.seq hg (ExS.seq call (ExS.seq_ret (ExS.ite (bc := true)
      (EvE.un (EvE.var h2) rfl) (truthy_boolVal true) (ExS.ret (EvE.const _))))),
      Or.inl ⟨rfl,rfl⟩⟩
  have hdb : d < 4294967295 := Nat.lt_trans low (by decide)
  rw [hm] at hm'
  cases hm'
  have hbd : b ≠ d := by intro e; subst d; rw [hm] at hfresh; contradiction
  have hsd : s ≠ d := by intro e; subst d; rw [hs] at hfresh; contradiction
  have hs' := (hframe s (Ne.symm hbs) hsd hso hsm).trans hs
  let t := splice blk (o+8) (encodeLE 8 (ptrPack (.ptr d 0)))
  have htlen : t.length = blk.length := splice_length _ _ _ (by rw [encodeLE_length]; omega)
  have ht8 : Fld t (o+8) (ptrPack (.ptr d 0)) :=
    Fld.splice_same (by omega) (ptrPack_lt2 hdb (by decide))
  have ht16 : Fld t (o+16) n := Fld.splice_other h16
    (by rw [encodeLE_length]; omega) (.inr (by rw [encodeLE_length]; omega))
  let lf := lc.upd 2 (.int IntTy.i32 1)
  have k2 : lf 2 = some (.int IntTy.i32 1) := by simp [lf]
  obtain ⟨hmove,hnull⟩ := array_move lf mid b o s so d n t src data
    (by simp [lf,h0]) (by simp [lf,h1]) ht' hs' hd hbs hbd hsd hsm (by omega)
    hsrc (by omega) ht8 ht16 hdb hn
  refine ⟨_,_,_,ExS.seq hg (ExS.seq call (ExS.seq (ExS.ite (bc := false)
    (EvE.un (EvE.var k2) rfl) (truthy_boolVal false) ExS.skip) hmove)),
    Or.inr ⟨rfl,hnull,mid,d,data,nc,post,hfresh,hd,hnc,low,hl,?_,hframe,rfl⟩⟩
  intro a old hp ha hfit
  obtain ⟨hf,he⟩ := hcopy a old hp ha hfit
  refine ⟨hf,?_⟩
  rw [he,List.take_append_of_le_length (by simp [hfit]),List.take_take,Nat.min_self]

/-- Move an inline value to an arbitrary offset while preserving the
    blocks referenced by its fields. -/
theorem ValAt.relocate {m m' : Mem} {b b' o dest : Nat} {v : Value} {ids : List Nat}
    {blk blk' : Block} (h : ValAt m b o v ids) (hb : m b = some blk) (hb' : m' b' = some blk')
    (ht : (blk'.drop dest).take 24 = (blk.drop o).take 24) (hl : dest + 24 ≤ blk'.length)
    (hM : b' ≠ allocMetaBlockId) (hn : b' ∉ ids) (hk : ∀ x ∈ ids, m' x = m x) :
    ValAt m' b' dest v ids := by
  have eq (i k : Nat) (hfit : i+k ≤ 24) :
      (blk'.drop (dest+i)).take k = (blk.drop (o+i)).take k := by
    have eq' := congrArg (fun l : Block => (l.drop i).take k) ht
    simpa only [List.drop_take,List.drop_drop,List.take_take,Nat.min_eq_left
      (show k ≤ 24-i by omega)] using eq'
  have f8 {i w : Nat} (hi : i+8 ≤ 24) (hf : Fld blk (o+i) w) : Fld blk' (dest+i) w :=
    ⟨by omega,(eq i 8 hi).trans hf.2.1,hf.2.2⟩
  have f4 {i w : Nat} (hi : i+4 ≤ 24) (hf : Fld32 blk (o+i) w) : Fld32 blk' (dest+i) w :=
    ⟨by omega,(eq i 4 hi).trans hf.2.1,hf.2.2⟩
  cases h with
  | null h1 _ _ h4 => rw [hb] at h1; cases h1; exact .null hb' hM (by omega) (f4 (i := 0) (by decide) h4)
  | bool h1 _ _ h4 h5 =>
    rw [hb] at h1; cases h1; exact .bool hb' hM (by omega) (f4 (i := 0) (by decide) h4) (f4 (by omega) h5)
  | int h1 _ _ h4 h5 =>
    rw [hb] at h1; cases h1; exact .int hb' hM (by omega) (f4 (i := 0) (by decide) h4) (f8 (by omega) h5)
  | real h1 _ _ h4 h5 =>
    rw [hb] at h1; cases h1; exact .real hb' hM (by omega) (f4 (i := 0) (by decide) h4) (f8 (by omega) h5)
  | string h1 _ _ h4 h5 h6 h7 h8 h9 =>
    rw [hb] at h1; cases h1
    exact .string hb' hM (by omega) (f4 (i := 0) (by decide) h4) (f8 (by omega) h5) (f8 (by omega) h6)
      (vfree_StrRepAt_frame h7 hk) h8 hn
  | array_nil h1 _ _ h4 h5 h6 =>
    rw [hb] at h1; cases h1
    exact .array_nil hb' hM (by omega) (f4 (i := 0) (by decide) h4) (f8 (by omega) h5) (f8 (by omega) h6)
  | array_cons h1 _ _ h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
    rw [hb] at h1; cases h1
    exact .array_cons hb' hM (by omega) (f4 (i := 0) (by decide) h4) h5 (fun e => hn (by simp [e])) h7
      (by obtain ⟨a, e, l⟩ := h8; exact ⟨a, (hk _ (by simp)).trans e, l⟩)
      (f8 (by omega) h9) (f8 (by omega) h10)
      (h11.congr (hk _ (by simp)) (fun x hx => hk x (List.mem_cons_of_mem _ hx))) h12 hn
  | object_nil h1 _ _ h4 h5 h6 =>
    rw [hb] at h1; cases h1
    exact .object_nil hb' hM (by omega) (f4 (i := 0) (by decide) h4) (f8 (by omega) h5) (f8 (by omega) h6)
  | object_cons h1 _ _ h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
    rw [hb] at h1; cases h1
    exact .object_cons hb' hM (by omega) (f4 (i := 0) (by decide) h4) h5 (fun e => hn (by simp [e])) h7
      (by obtain ⟨a, e, l⟩ := h8; exact ⟨a, (hk _ (by simp)).trans e, l⟩)
      (f8 (by omega) h9) (f8 (by omega) h10)
      (h11.congr (hk _ (by simp)) (fun x hx => hk x (List.mem_cons_of_mem _ hx))) h12 hn

/-- The backing array owns its old cells, while the payloads of those
    cells are retained when the backing array moves. -/
def ArrayStorage (m : Mem) (ptr : Val) (vs : List Value) (ids : List Nat) : Prop :=
  (ptr = .null ∧ vs = [] ∧ ids = []) ∨
  ∃ a old, ptr = .ptr a 0 ∧ a < 4294967295 ∧ m a = some old ∧
    24 * vs.length ≤ old.length ∧ ValListAt m a 0 vs ids

theorem array_append_take_correct {b o s so : Nat} {blk src : Block} {ptr : Val}
    {vs : List Value} {v : Value} {ids children : List Nat} {m : Mem}
    (lc : Locals) (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.ptr s so))
    (hm : m b = some blk) (hs : m s = some src)
    (hbs : b ≠ s) (hsm : s ≠ allocMetaBlockId) (hbm : b ≠ allocMetaBlockId)
    (hlen : o+24 ≤ blk.length) (hsrc : so+24 ≤ src.length)
    (ht : Fld32 blk o 5) (h8 : Fld blk (o+8) (ptrPack ptr)) (h16 : Fld blk (o+16) vs.length)
    (hmul : 24*vs.length < 18446744073709551616)
    (hold : ArrayStorage m ptr vs ids) (hv : ValAt m s so v children)
    (hbo : b ∉ reserveOldIds ptr) (hso : s ∉ reserveOldIds ptr)
    (hnd : (ids ++ children).Nodup)
    (hsep : ∀ x ∈ ids ++ children, x ≠ b ∧ x ≠ s ∧ x ≠ allocMetaBlockId ∧ x ∉ reserveOldIds ptr) :
    ∃ lf r out, ExS Gen.prog ⟨lc,m,false⟩ Gen.tg3json_array_append_take.body
      (.ret (some r)) ⟨lf,out,false⟩ ∧
      ((r = .int IntTy.i32 0 ∧ out = m) ∨
       (r = .int IntTy.i32 1 ∧ ValAt out s so .null [] ∧
        ∃ d, m d = none ∧ d < stackBlockBase ∧ ValAt out b o (.array (vs ++ [v])) (d :: (ids ++ children)) ∧
        (∀ a ∈ reserveOldIds ptr, out a = none) ∧
        (∀ x, x ≠ b → x ≠ s → x ≠ d → x ∉ reserveOldIds ptr → x ≠ allocMetaBlockId →
          out x = m x))) := by
  obtain ⟨lf,r,out,hx,hpost⟩ := array_append_take_raw lc m b o s so vs.length blk src ptr
    h0 h1 hm hs hbs hsm hbm hlen hsrc ht h8 h16 (by omega) hmul (by
      rcases hold with ⟨hp,he,_⟩ | ⟨a,old,hp,ha,hm',hl,_⟩
      · exact Or.inl ⟨hp,by simp [he]⟩
      · rw [hp] at hbo
        exact Or.inr ⟨a,old,hp,ha,hm',hl,by simpa [reserveOldIds] using hbo,
          by unfold allocMetaBlockId; omega⟩) hso
  refine ⟨lf,r,out,hx,?_⟩
  rcases hpost with hf | ⟨hr,hnull,mid,d,data,nc,_,hfresh,hd,hnc,low,hl,hcopy,hframe,heq⟩
  · exact Or.inl hf
  have hdb : d < 4294967295 := Nat.lt_trans low (by decide)
  refine Or.inr ⟨hr,hnull,d,hfresh,low,?_,?_,?_⟩
  all_goals
    have hbd : b ≠ d := by intro e; subst d; rw [hm] at hfresh; contradiction
    have hsd : s ≠ d := by intro e; subst d; rw [hs] at hfresh; contradiction
  · have hdm : d ≠ allocMetaBlockId := by unfold allocMetaBlockId; omega
    have hnew : d ∉ ids ++ children := by
      intro hin
      have live : (m d).isSome := by
        rcases List.mem_append.mp hin with hi | hi
        · rcases hold with ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,_,hlist⟩
          · simp at hi
          · exact hlist.ids_live _ hi
        · exact hv.ids_live _ hi
      simp [hfresh] at live
    have keep (x : Nat) (hi : x ∈ ids ++ children) : out x = m x := by
      obtain ⟨hb,hs,hm',ho⟩ := hsep x hi
      have hxd : x ≠ d := by intro e; subst x; contradiction
      rw [heq]
      simp [initValueMem,Mem.upd,hb,hs,hxd,hframe x hb hxd ho hm']
    let copied := (src.drop so).take 24
    let d' := splice data (24*vs.length) copied
    have hcl : copied.length = 24 := by simp [copied]; omega
    have hdl : d'.length = data.length := splice_length _ _ _ (by omega)
    have hmd : out d = some d' := by
      rw [heq]
      simp [initValueMem,Mem.upd,Ne.symm hbd,Ne.symm hsd,d',copied]
    have hpre : d'.take (24*vs.length) = data.take (24*vs.length) := by
      unfold d' splice
      rw [List.append_assoc,List.take_append_of_le_length (by simp; omega),List.take_take,Nat.min_self]
    have hlast : (d'.drop (24*vs.length)).take 24 = copied := by
      have hfirst : (data.take (24*vs.length)).length = 24*vs.length := by simp; omega
      unfold d' splice
      rw [List.append_assoc,List.drop_append_of_le_length (by omega),
        List.drop_eq_nil_of_le (by omega),List.nil_append,show 24 = copied.length from hcl.symm,List.take_left]
    have hlist : ValListAt out d 0 vs ids := by
      rcases hold with ⟨_,rfl,rfl⟩ | ⟨a,old,hp,_,ha,hsize,hlist⟩
      · exact .nil
      exact ValListAt.move ha hmd (hpre.trans (hcopy a old hp ha hsize).2)
        (by omega) hdm hlist (by omega)
        (fun hi => hnew (List.mem_append_left _ hi))
        (fun x hi => keep x (List.mem_append_left _ hi))
    have hitem := hv.relocate hs hmd hlast (by omega) hdm
      (fun hi => hnew (List.mem_append_right _ hi)) (fun x hi => keep x (List.mem_append_right _ hi))
    have hall := ValListAt.snoc hlist (by simpa using hitem : ValAt out d (0+24*vs.length) v children)
    let t := splice blk (o+8) (encodeLE 8 (ptrPack (.ptr d 0)))
    let u := splice t (o+16) (encodeLE 8 (vs.length+1))
    have htlen : t.length = blk.length := splice_length _ _ _ (by rw [encodeLE_length]; omega)
    have hul : u.length = blk.length := by
      unfold u
      rw [splice_length _ _ _ (by rw [encodeLE_length]; omega),htlen]
    have hmb : out b = some u := by rw [heq]; simp [Mem.upd,u,t]
    have hty : Fld32 u o 5 := by
      apply Fld32.splice_other (o := o+16) (bs := encodeLE 8 (vs.length+1))
      · exact Fld32.splice_other ht (by rw [encodeLE_length]; omega) (.inl (by omega))
      · rw [encodeLE_length]; omega
      · left; omega
    have hu8 : Fld u (o+8) (ptrPack (.ptr d 0)) := by
      apply Fld.splice_other (o := o+16) (bs := encodeLE 8 (vs.length+1))
      · exact Fld.splice_same (by omega) (ptrPack_lt2 hdb (by decide))
      · rw [encodeLE_length]; omega
      · left; omega
    have hu16 : Fld u (o+16) (vs ++ [v]).length := by
      rw [List.length_append,List.length_singleton]
      exact Fld.splice_same (by omega) (by omega)
    have hbsz : 24*(vs ++ [v]).length ≤ d'.length := by simp; omega
    have hbn : b ∉ d :: (ids ++ children) := by
      simp only [List.mem_cons,not_or]
      exact ⟨hbd,fun hi => (hsep b hi).1 rfl⟩
    generalize he : vs ++ [v] = ws at hall hu16 hbsz ⊢
    cases ws with
    | nil => simp at he
    | cons w ws =>
      exact .array_cons hmb hbm (by omega) hty hdb (Ne.symm hbd) hdm ⟨d',hmd,hbsz⟩
        hu8 hu16 hall (List.nodup_cons.mpr ⟨hnew,hnd⟩) hbn
  · intro a hi
    rcases hold with ⟨rfl,_,_⟩ | ⟨db,old,rfl,_,ha,hsize,_⟩
    · simp [reserveOldIds] at hi
    simp [reserveOldIds] at hi hbo hso
    subst a
    have had : db ≠ d := by intro e; subst db; rw [ha] at hfresh; contradiction
    rw [heq]
    simp [initValueMem,Mem.upd,Ne.symm hbo,Ne.symm hso,had,(hcopy db old rfl ha hsize).1]
  · intro x hb hxs hxd ho hmeta
    rw [heq]
    simp [initValueMem,Mem.upd,hb,hxs,hxd,hframe x hb hxd ho hmeta]

end GlTF.C.Proofs
