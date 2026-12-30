import GlTF.C.Proofs.T7Numbers
import GlTF.C.Proofs.T7SetString

/-! The string-array writer reuses a stack cell across the loop.  The cell
    is separate from the array and every string it owns. -/
namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.C.Alloc
set_option maxHeartbeats 7000000
set_option maxRecDepth 30000

structure ArrayBuild (orig m : Mem) (b o t : Nat) (vs : List Value) (ids : List Nat) : Prop where
  val : ValAt m b o (.array vs) ids
  owned : ∀ x ∈ ids, x < stackBlockBase ∧ orig x = none
  frame : ∀ x, x ≠ b → x ≠ t → x ∉ ids → x ≠ allocMetaBlockId → m x = orig x

namespace ArrayBuild
variable {orig m m' : Mem} {b o t : Nat} {vs : List Value} {ids : List Nat}

theorem live (h : ArrayBuild orig m b o t vs ids) {x : Nat} {blk : Block}
    (hx : orig x = some blk) (xb : x ≠ b) (xt : x ≠ t) (xm : x ≠ allocMetaBlockId) :
    m x = some blk :=
  (h.frame x xb xt (fun hi => by have := (h.owned x hi).2; rw [hx] at this; contradiction) xm).trans hx

theorem fresh (h : ArrayBuild orig m b o t vs ids) {x : Nat}
    (low : x < stackBlockBase) (high : stackBlockBase ≤ t) (empty : m x = none) :
    orig x = none := by
  have xb : x ≠ b := by
    obtain ⟨_,hb,_,_⟩ := valAt_type h.val
    intro e; rw [e,hb] at empty; contradiction
  have xi : x ∉ ids := fun hi => by have := h.val.ids_live x hi; simp [empty] at this
  exact (h.frame x xb (by omega) xi (Nat.ne_of_lt (Nat.lt_trans low (by decide)))).symm.trans empty

theorem target (val : ValAt m b o (.array vs) ids) (lo : ∀ x ∈ ids, x < stackBlockBase) (small : vs.length < 4294967296) :
    ∃ blk ptr children, AppendTarget m b o vs blk ptr children ∧
      ids = reserveOldIds ptr ++ children := by
  cases val with
  | array_nil hm bm len tag data count =>
    exact ⟨_,.null,[],⟨hm,bm,len,tag,data,count,by simp,.inl ⟨rfl,rfl,rfl⟩,
      by simp,by simp,by simp [reserveOldIds]⟩,rfl⟩
  | @array_cons _ _ cell x xs d children hm bm len tag low db _ hb data count items nd bn =>
    obtain ⟨buf,hd,cap⟩ := hb
    have hn := List.nodup_cons.mp nd
    refine ⟨cell,.ptr d 0,children,⟨hm,bm,len,tag,data,count,by omega,
      .inr ⟨d,buf,rfl,low,hd,cap,items⟩,hn.2,?_,by simp [reserveOldIds,Ne.symm db]⟩,rfl⟩
    intro a ha
    have ax := List.mem_cons_of_mem d ha
    exact ⟨fun e => bn (e ▸ ax),Nat.ne_of_lt (Nat.lt_trans (lo a ax) (by decide)),
      by simpa [reserveOldIds] using (show a ≠ d from fun e => hn.1 (e ▸ ha))⟩

theorem changeTemp (h : ArrayBuild orig m b o t vs ids)
    (high : stackBlockBase ≤ t) (bt : b ≠ t)
    (same : ∀ x, x ≠ t → x ≠ allocMetaBlockId → m' x = m x) :
    ArrayBuild orig m' b o t vs ids := by
  refine ⟨h.val.congr (same _ bt (valAt_meta' h.val)) ?_,h.owned,
    fun x xb xt xi xm => (same x xt xm).trans (h.frame x xb xt xi xm)⟩
  intro x hx
  have low := (h.owned _ hx).1
  exact same _ (by omega) (Nat.ne_of_lt (Nat.lt_trans low (by decide)))

/-- Append a freshly allocated string. On push failure both the old array
    and the incoming string are accounted for before the caller frees the array. -/
theorem push {lc : Locals} {n : Nat} {bytes : Bytes}
    (h : ArrayBuild orig m b o t vs ids) (high : stackBlockBase ≤ t)
    (bt : b ≠ t) (tm : t ≠ allocMetaBlockId) (small : vs.length < 4294967296)
    (s : ValAt m' t 0 (.string bytes) [n]) (empty : m n = none) (low : n < stackBlockBase)
    (same : ∀ x, x ≠ t → x ≠ n → x ≠ allocMetaBlockId → m' x = m x)
    (h2 : lc 2 = some (.ptr b o)) (h5 : lc 5 = some (.ptr t 0)) :
    ∃ out r, ExS Gen.prog ⟨lc,m',false⟩ (.call (some 4) 294 [.var 2,.var 5]) .normal
      ⟨lc.upd 4 r,out,false⟩ ∧
      ((r = .int IntTy.i32 0 ∧ ArrayBuild orig out b o t vs ids) ∨
       (r = .int IntTy.i32 1 ∧ ValAt out t 0 .null [] ∧
        ∃ owned, ArrayBuild orig out b o t (vs ++ [.string bytes]) owned)) := by
  have ni : n ∉ ids := fun hi => by have := h.val.ids_live n hi; simp [empty] at this
  have bn : b ≠ n := by
    obtain ⟨_,hb,_,_⟩ := valAt_type h.val
    intro e; rw [e,empty] at hb; contradiction
  have tiny (x : Nat) (hi : x ∈ ids) : x ≠ t ∧ x ≠ allocMetaBlockId := by
    have lx := (h.owned x hi).1
    exact ⟨by omega,Nat.ne_of_lt (Nat.lt_trans lx (by decide))⟩
  have val := h.val.congr (same b bt bn (valAt_meta' h.val)) (by
    intro x hx
    exact same x (tiny x hx).1 (fun e => ni (e ▸ hx)) (tiny x hx).2)
  obtain ⟨cell,p,children,a,splitIds⟩ :=
    target val (fun x hx => (h.owned x hx).1) small
  have old (x : Nat) (hx : x ∈ reserveOldIds p) : x ∈ ids := by
    rw [splitIds]; exact List.mem_append_left _ hx
  have child (x : Nat) (hx : x ∈ children) : x ∈ ids := by
    rw [splitIds]; exact List.mem_append_right _ hx
  obtain ⟨src,hs,len,_⟩ := valAt_type s
  obtain ⟨r,out,call,post⟩ := json_push_take_call_dst (lc := lc) (m := m')
    (a0 := .var 2) (a1 := .var 5) (d := 4) (EvE.var h2) (EvE.var h5) a.root hs bt tm
    a.notMeta a.space len a.tag a.data a.count a.size a.storage s a.outside
    (fun ht => (tiny t (old t ht)).1 rfl)
    (List.nodup_append.mpr ⟨a.distinct,by simp,by
      intro x hx y hy e
      simp at hy
      exact ni ((e.trans hy) ▸ child x hx)⟩)
    (by
      intro x hx
      rcases List.mem_append.mp hx with hi | hi
      · exact ⟨(a.sep x hi).1,(tiny x (child x hi)).1,(a.sep x hi).2⟩
      · simp at hi
        subst x
        exact ⟨Ne.symm bn,by omega,Nat.ne_of_lt (Nat.lt_trans low (by decide)),
          fun hn => ni (old n hn)⟩)
  refine ⟨out,r,call,?_⟩
  rcases post with ⟨hr,hn,d,hd,ld,v,freed,keep⟩ | ⟨hr,hf⟩
  · have dn : d ≠ n := by
      intro e
      have live := s.ids_live n (by simp)
      rw [e] at hd; simp [hd] at live
    have dm : d ≠ allocMetaBlockId := Nat.ne_of_lt (Nat.lt_trans ld (by decide))
    have df := h.fresh ld high ((same d (by omega) dn dm).symm.trans hd)
    refine .inr ⟨hr,hn,_,v,?_,?_⟩
    · intro x hx
      simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | hi | rfl
      · exact ⟨ld,df⟩
      · exact h.owned _ (child _ hi)
      · exact ⟨low,h.fresh low high empty⟩
    intro x xb xt xi xm
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false,not_or] at xi
    by_cases hx : x ∈ reserveOldIds p
    · exact (freed x hx).trans (h.owned x (old x hx)).2.symm
    have xo : x ∉ ids := by rw [splitIds]; simp [hx,xi.2.1]
    exact (keep x xb xt xi.1 hx xm).trans
      ((same x xt xi.2.2 xm).trans (h.frame x xb xt xo xm))
  · refine .inl ⟨hr,h.changeTemp high bt ?_⟩
    intro x xt xm
    by_cases e : x = n
    · subst x
      exact (hf.2.2.1 n (by simp)).trans empty.symm
    exact (hf.2.2.2.1 x xt (by simp [e])).trans (same x xt e xm)

end ArrayBuild

namespace StringArray
variable {orig m : Mem} {lc : Locals} {b o t a q i n : Nat} {src : Block}
  {vs : List Value} {ids : List Nat}

def Field (orig : Mem) (b : Nat) (src : Block) (pos : Nat) : Option Bytes → Prop
  | none => Fld src pos 0
  | some bytes => ∃ sb off len data, Fld src pos (ptrPack (.ptr sb off)) ∧
      sb < 4294967295 ∧ off < 4294967296 ∧ sb ≠ b ∧ orig sb = some data ∧
      Fld32 src (pos+8) len ∧ off+len ≤ data.length ∧ (data.drop off).take len = bytes

private def itemE : Expr := .index (.var 0) (.var 3) 16
private def dataE : Expr := .load .ptr (.field itemE 0)
private def lengthE : Expr := .cast IntTy.u64 (.load (.int IntTy.u32) (.field itemE 8))
private def check : Expr := .bin .lt (some IntTy.u32) (.var 3) (.var 1)
private def next : Stmt := .set 3 (.cast IntTy.u32 (.bin .add (some IntTy.u32)
  (.cast IntTy.u32 (.var 3)) (.const (.int IntTy.u32 1))))
private def cleanup : Stmt :=
  .ite (.un .lnot IntTy.i32 (.var 4))
    (.seq (.call none 110 [.var 2]) (.ret (some (.const (.int IntTy.i32 0))))) .skip
private def step : Stmt :=
  .seq (.ite (.un .lnot IntTy.i32 dataE) .cont .skip)
    (.seq (.call (some 4) 262 [.var 5,dataE,lengthE])
      (.seq cleanup (.seq (.call (some 4) 294 [.var 2,.var 5]) cleanup)))
private def loopBody : Stmt := .ite check step .brk

def values (xs : List (Option Bytes)) : List Value := xs.filterMap (fun x => x.map Value.string)

def Failed (orig out : Mem) (b o t : Nat) : Prop :=
  ValAt out b o .null [] ∧ ∀ x, x ≠ b → x ≠ t → x ≠ allocMetaBlockId → out x = orig x

private theorem clean (h : ArrayBuild orig m b o t vs ids) (h2 : lc 2 = some (.ptr b o))
    (h4 : lc 4 = some (.int IntTy.i32 0)) :
    ∃ out, ExS Gen.prog ⟨lc,m,false⟩ cleanup (.ret (some (.int IntTy.i32 0)))
      ⟨lc,out,false⟩ ∧ Failed orig out b o t := by
  obtain ⟨out,run,hf⟩ := value_free_call lc m b o _ ids (.var 2)
    (EvE.var h2) (valAt_meta' h.val) h.val
  refine ⟨out,ExS.ite (bc := true) (vc := boolVal true) (EvE.un (EvE.var h4) rfl) rfl
    (ExS.seq run (ExS.ret (EvE.const _))),hf.1,?_⟩
  intro x xb xt xm
  by_cases hi : x ∈ ids
  · exact (hf.2.2.1 x hi).trans (h.owned x hi).2.symm
  exact (hf.2.2.2.1 x xb hi).trans (h.frame x xb xt hi xm)

private theorem add {bytes : Bytes} {tmp : Block}
    (h : ArrayBuild orig m b o t vs ids) (high : stackBlockBase ≤ t)
    (bt : b ≠ t) (tm : t ≠ allocMetaBlockId) (fresh : orig t = none)
    (small : vs.length < 4294967296) (hs : m a = some src)
    (field : Field orig b src (q+i*16) (some bytes))
    (ht : m t = some tmp) (size : 24 ≤ tmp.length)
    (h0 : lc 0 = some (.ptr a q)) (h2 : lc 2 = some (.ptr b o))
    (h3 : lc 3 = some (.int IntTy.u32 i)) (h5 : lc 5 = some (.ptr t 0)) :
    ∃ out result, ExS Gen.prog ⟨lc,m,false⟩ step result
      ⟨lc.upd 4 (.int IntTy.i32 (match result with | .normal => 1 | _ => 0)),out,false⟩ ∧
      ((result = .normal ∧ ValAt out t 0 .null [] ∧
        ∃ owned, ArrayBuild orig out b o t (vs ++ [.string bytes]) owned) ∨
       (result = .ret (some (.int IntTy.i32 0)) ∧ Failed orig out b o t)) := by
  obtain ⟨sb,off,len,data,hp,low,offLo,sbne,hm,hl,lenOk,rfl⟩ := field
  have st : sb ≠ t := by intro e; rw [e,fresh] at hm; contradiction
  have sm : sb ≠ allocMetaBlockId := by unfold allocMetaBlockId; omega
  have srcNow := h.live hm sbne st sm
  have idx := evIndexPtrVar lc m false 3 a q i src (.var 0) 16
    (EvE.var h0) h3 (by have := hp.1; omega) hs
  have ptr : EvE Gen.prog ⟨lc,m,false⟩ dataE (.ptr sb off) :=
    evLoadPtrK (evFieldShift idx hs (by have := hp.1; omega)) hs hp low offLo
  have test : ExS Gen.prog ⟨lc,m,false⟩
      (.ite (.un .lnot IntTy.i32 dataE) .cont .skip) .normal ⟨lc,m,false⟩ :=
    ExS.ite (bc := false) (evLnotPtr ptr) rfl ExS.skip
  have length : EvE Gen.prog ⟨lc,m,false⟩ lengthE (.int IntTy.u64 len) :=
    EvE.cast (evLoadU32Fld (evFieldShift idx hs (by have := hl.1; omega)) hs hl)
      (evalCast_u64_u32 len hl.2.2)
  let args := [Val.ptr t 0,.ptr sb off,.int IntTy.u64 len]
  have ha : EvArgs Gen.prog ⟨lc,m,false⟩ [.var 5,dataE,lengthE] args :=
    EvArgs.cons (EvE.var h5) (EvArgs.cons ptr (EvArgs.cons length EvArgs.nil))
  let frame := frameLocals [0,1,2] args
  let before := m.upd t (splice (valInitBlock tmp 0) 0 (encodeLE 4 4))
  have bound : len+1 < 18446744073709551616 := by have := hl.2.2; omega
  obtain ⟨id,mem,alloc⟩ := string_alloc_result before (len+1)
  cases id with
  | none =>
    obtain ⟨mid,body,_,same⟩ := value_init_string_n_fail frame m mem t 0 sb off len tmp
      rfl (.inl rfl) rfl ht size tm bound alloc
    have call := ExS.call_dst (d := 4) (f := 262) (fn := Gen.tg3json_value_init_string_n)
      ha rfl rfl body
    obtain ⟨out,free,fail⟩ := clean (lc := lc.upd 4 (.int IntTy.i32 0))
      (h.changeTemp (m' := mid) high bt (fun x xt _ => same x xt)) (by simp [h2]) (by simp)
    exact ⟨out,_,ExS.seq test (ExS.seq call (ExS.seq_ret free)),.inr ⟨rfl,fail⟩⟩
  | some nb =>
    obtain ⟨_,body,str⟩ := value_init_string_n_correct frame m t 0 sb off tmp data len
      rfl (.inl rfl) rfl ht size srcNow lenOk st tm sm bound alloc
    have call := ExS.call_dst (d := 4) (f := 262) (fn := Gen.tg3json_value_init_string_n)
      ha rfl rfl body
    obtain ⟨empty,lo,_⟩ := allocStep_success alloc
    have nt : nb ≠ t := by omega
    have old : m nb = none := by simpa [before,nt] using empty
    let l := lc.upd 4 (.int IntTy.i32 1)
    obtain ⟨mid,r,take,post⟩ := h.push (lc := l) high bt tm small str old lo
      (by intro x xt xn xm; simp [xt,xn,allocStep_success_other alloc xm xn,before])
      (by simp [l,h2]) (by simp [l,h5])
    have pass (mem : Mem) : ExS Gen.prog ⟨l,mem,false⟩ cleanup .normal ⟨l,mem,false⟩ :=
      ExS.ite (bc := false) (vc := boolVal false)
        (EvE.un (EvE.var (v := .int IntTy.i32 1) (by simp [l])) rfl) rfl ExS.skip
    rcases post with ⟨hr,state⟩ | ⟨hr,hn,own,state⟩
    · subst r
      obtain ⟨out,free,fail⟩ := clean (lc := l.upd 4 (.int IntTy.i32 0)) state
        (by simp [l,h2]) (by simp)
      rw [show l.upd 4 (.int IntTy.i32 0) = lc.upd 4 (.int IntTy.i32 0) by simp [l]] at take free
      exact ⟨out,_,ExS.seq test (ExS.seq call (ExS.seq (pass _) (ExS.seq take free))),
        .inr ⟨rfl,fail⟩⟩
    · subst r
      rw [show l.upd 4 (.int IntTy.i32 1) = l by simp [l]] at take
      exact ⟨mid,.normal,ExS.seq test (ExS.seq call (ExS.seq (pass _) (ExS.seq take (pass _)))),
        .inl ⟨rfl,hn,own,state⟩⟩

private theorem advance (h3 : lc 3 = some (.int IntTy.u32 i)) (small : i+1 < 4294967296) :
    ExS Gen.prog ⟨lc,m,false⟩ next .normal ⟨lc.upd 3 (.int IntTy.u32 (i+1)),m,false⟩ :=
  ExS.set (EvE.cast (EvE.bin
    (EvE.cast (EvE.var h3) (vfree_cast_u32_self i (by omega)))
    (EvE.const _) (evalBin_add_u32 i 1 (by omega) (by decide) small))
    (vfree_cast_u32_self (i+1) small))

private theorem loop (todo : List (Option Bytes))
    (fields : ∀ j v, todo[j]? = some v → Field orig b src (q+(i+j)*16) v)
    (high : stackBlockBase ≤ t) (bt : b ≠ t) (tm : t ≠ allocMetaBlockId)
    (fresh : orig t = none) (hs : orig a = some src) (am : a ≠ allocMetaBlockId)
    (ab : a ≠ b) (small : n < 4294967296)
    (h : ArrayBuild orig m b o t vs ids) (tmp : ∃ cell, m t = some cell ∧ 24 ≤ cell.length)
    (count : i + todo.length = n) (index : vs.length ≤ i)
    (h0 : lc 0 = some (.ptr a q)) (h1 : lc 1 = some (.int IntTy.u32 n))
    (h2 : lc 2 = some (.ptr b o)) (h3 : lc 3 = some (.int IntTy.u32 i))
    (h5 : lc 5 = some (.ptr t 0)) :
    ∃ l out result, ExS Gen.prog ⟨lc,m,false⟩ (.loop loopBody next) result ⟨l,out,false⟩ ∧
      ((result = .normal ∧ ∃ owned, ArrayBuild orig out b o t (vs ++ values todo) owned) ∨
       (result = .ret (some (.int IntTy.i32 0)) ∧ Failed orig out b o t)) := by
  induction todo generalizing i vs ids m lc with
  | nil =>
    simp at count
    subst i
    have cmp : EvE Gen.prog ⟨lc,m,false⟩ check (boolVal false) := by
      have e := evalBin_lt_u32 n n small small
      simp only [Nat.lt_irrefl, decide_false] at e
      exact EvE.bin (EvE.var h3) (EvE.var h1) e
    exact ⟨lc,m,.normal,ExS.loop_brk (ExS.ite (bc := false) cmp rfl ExS.brk),
      .inl ⟨rfl,ids,by simpa [values] using h⟩⟩
  | cons v rest ih =>
    simp only [List.length_cons] at count
    have lt : i < n := by omega
    have cmp : EvE Gen.prog ⟨lc,m,false⟩ check (boolVal true) :=
      EvE.bin (EvE.var h3) (EvE.var h1) (by
        rw [evalBin_lt_u32 i n (by omega) small, decide_eq_true lt])
    have at' : a ≠ t := by intro e; rw [e,fresh] at hs; contradiction
    have srcNow := h.live hs ab at' am
    have tail : ∀ j w, rest[j]? = some w → Field orig b src (q+(i+1+j)*16) w := by
      intro j w hj
      rw [show i+1+j = i+(j+1) by omega]
      exact fields (j+1) w (by simpa using hj)
    cases v with
    | none =>
      have field : Fld src (q+i*16) 0 := fields 0 none rfl
      have idx := evIndexPtrVar lc m false 3 a q i src (.var 0) 16
        (EvE.var h0) h3 (by have := field.1; omega) srcNow
      have data : EvE Gen.prog ⟨lc,m,false⟩ dataE .null :=
        evLoadNullAt (evFieldShift idx srcNow (by have := field.1; omega)) srcNow field
      have skip : ExS Gen.prog ⟨lc,m,false⟩ loopBody .cont ⟨lc,m,false⟩ :=
        ExS.ite (bc := true) cmp rfl (ExS.seq_cont
          (ExS.ite (bc := true) (evLnotNull data) rfl ExS.cont))
      obtain ⟨last,out,result,run,post⟩ := ih (lc := lc.upd 3 (.int IntTy.u32 (i+1)))
        tail h tmp (by omega) (by omega) (by simp [h0]) (by simp [h1]) (by simp [h2])
        (by simp) (by simp [h5])
      exact ⟨last,out,result,ExS.loop_next skip (.inr rfl) (advance h3 (by omega)) run,
        by simpa [values] using post⟩
    | some bytes =>
      obtain ⟨cell,hc,size⟩ := tmp
      obtain ⟨mid,res,ex,post⟩ := add h high bt tm fresh (by omega) srcNow
        (fields 0 (some bytes) rfl) hc size h0 h2 h3 h5
      rcases post with ⟨rfl,hn,owned,h'⟩ | ⟨rfl,fail⟩
      · let l := lc.upd 4 (.int IntTy.i32 1)
        have body : ExS Gen.prog ⟨lc,m,false⟩ loopBody .normal ⟨l,mid,false⟩ :=
          ExS.ite (bc := true) cmp rfl ex
        obtain ⟨last,out,result,run,post⟩ := ih (lc := l.upd 3 (.int IntTy.u32 (i+1)))
          tail h' (valAt_blk24' hn) (by omega) (by simp; omega)
          (by simp [l,h0]) (by simp [l,h1]) (by simp [l,h2]) (by simp) (by simp [l,h5])
        exact ⟨last,out,result,ExS.loop_next body (.inl rfl)
          (advance (by simp [l,h3]) (by omega)) run,by simpa [values] using post⟩
      · exact ⟨_,mid,_,ExS.loop_ret (ExS.ite (bc := true) cmp rfl ex),.inr ⟨rfl,fail⟩⟩

theorem correct {depth : Nat} {xs : List (Option Bytes)} {blk : Block}
    (fields : ∀ j v, xs[j]? = some v → Field orig b src (q+j*16) v)
    (stack : StackPrefix orig depth) (room : depth < 65536)
    (hs : orig a = some src) (am : a ≠ allocMetaBlockId) (ab : a ≠ b)
    (small : xs.length < 4294967296) (hb : orig b = some blk)
    (space : o+24 ≤ blk.length) (bm : b ≠ allocMetaBlockId)
    (h0 : lc 0 = some (.ptr a q)) (h1 : lc 1 = some (.int IntTy.u32 xs.length))
    (h2 : lc 2 = some (.ptr b o)) :
    ∃ l out r, ExS Gen.prog ⟨lc,orig,false⟩ Gen.tg3__json_from_string_array.body
      (.ret (some r)) ⟨l,out,false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ ∃ owned,
        ArrayBuild orig out b o (stackSlot depth) (values xs) owned) ∨
       (r = .int IntTy.i32 0 ∧ Failed orig out b o (stackSlot depth))) := by
  let t := stackSlot depth
  let l := lc.upd 5 (.ptr t 0)
  let z : Block := List.replicate 24 0
  let mz := orig.upd t z
  let m := mz.upd b (splice (valInitBlock blk o) o (encodeLE 4 5))
  have fresh : orig t = none := stack.free depth (Nat.le_refl _) room
  have bt : b ≠ t := by intro e; rw [e,fresh] at hb; contradiction
  have push := stack.exec (p := Gen.prog) (lc := lc) (d := 5) (n := 24) room (by decide)
  have hm : mz b = some blk := by simp [mz,bt,hb]
  obtain ⟨_,init,hv⟩ := value_init_array_correct (frameLocals [0] [.ptr b o])
    mz b o blk rfl hm space bm
  have start : ExS Gen.prog ⟨l,mz,false⟩ (.call none 263 [.var 2]) .normal ⟨l,m,false⟩ :=
    ExS.call (p := Gen.prog) (s := ⟨l,mz,false⟩) (f := 263) (fn := Gen.tg3json_value_init_array)
      (EvArgs.cons (EvE.var (i := 2) (by simp [l,h2])) EvArgs.nil) rfl rfl init (.inl rfl)
  have state : ArrayBuild orig m b o t [] [] :=
    ⟨hv,by simp,fun x xb xt _ _ => by simp [m,mz,xb,xt]⟩
  let l' := l.upd 3 (.int IntTy.u32 0)
  have zero : ExS Gen.prog ⟨l,m,false⟩ (.set 3 (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
      .normal ⟨l',m,false⟩ := ExS.set (EvE.cast (EvE.const _) rfl)
  have bounds := stackSlot_bounds room
  obtain ⟨last,out,result,run,post⟩ := loop (lc := l') (i := 0) (n := xs.length) xs
    (by simpa using fields) bounds.1 bt (Nat.ne_of_lt bounds.2.2) fresh hs am ab small state
    ⟨z,by change m t = some z; simp [m,mz,Ne.symm bt],by simp [z]⟩ (by simp) (by simp)
    (by simp [l',l,h0]) (by simp [l',l,h1]) (by simp [l',l,h2]) (by simp [l']) (by simp [l',l,t])
  rcases post with ⟨rfl,owned,ok⟩ | ⟨rfl,fail⟩
  · exact ⟨last,out,_,ExS.seq push (ExS.seq start (ExS.seq (ExS.seq zero run)
      (ExS.ret (EvE.const _)))),.inl ⟨rfl,owned,by simpa using ok⟩⟩
  · exact ⟨last,out,_,ExS.seq push (ExS.seq start (ExS.seq_ret (ExS.seq zero run))),.inr ⟨rfl,fail⟩⟩

theorem call {depth d : Nat} {args : List Expr} {xs : List (Option Bytes)} {blk : Block}
    (fields : ∀ j v, xs[j]? = some v → Field orig b src (q+j*16) v)
    (stack : StackPrefix orig depth) (room : depth < 65536)
    (hs : orig a = some src) (am : a ≠ allocMetaBlockId) (ab : a ≠ b)
    (small : xs.length < 4294967296) (hb : orig b = some blk)
    (space : 24 ≤ blk.length) (bm : b ≠ allocMetaBlockId)
    (argsOk : EvArgs Gen.prog ⟨lc,orig,false⟩ args
      [.ptr a q,.int IntTy.u32 xs.length,.ptr b 0]) :
    ∃ out r, ExS Gen.prog ⟨lc,orig,false⟩ (.callS (some d) 319 args) .normal
      ⟨lc.upd d r,out,false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ ∃ owned, NumberKind.Built orig out b (values xs) owned) ∨
       (r = .int IntTy.i32 0 ∧ NumberKind.Failed orig out b 0)) := by
  obtain ⟨_,out,r,body,post⟩ := correct (o := 0)
    (lc := frameLocals [0,1,2] [.ptr a q,.int IntTy.u32 xs.length,.ptr b 0])
    fields stack room hs am ab small hb space bm rfl rfl rfl
  refine ⟨restoreStack orig out,r,ExS.callS_dst (fn := Gen.tg3__json_from_string_array)
    argsOk rfl rfl body,?_⟩
  have root : restoreStack orig out b = out b := restore_live (by simp [hb])
  have localGone : restoreStack orig out (stackSlot depth) = orig (stackSlot depth) := by
    have e := stack.free depth (Nat.le_refl _) room
    exact (restore_new (stackSlot_bounds room).1 e).trans e.symm
  rcases post with ⟨hr,owned,state⟩ | ⟨hr,hf⟩
  · refine .inl ⟨hr,owned,state.val.congr root (fun x hx => restore_heap (state.owned x hx).1),
      state.owned,?_⟩
    intro x xb xi xm
    by_cases e : x = stackSlot depth
    · exact e.symm ▸ localGone
    exact restore_frame (state.frame x xb e xi xm)
  · refine .inr ⟨hr,hf.1.congr root (by simp),?_⟩
    intro x xb xm
    by_cases e : x = stackSlot depth
    · exact e.symm ▸ localGone
    exact restore_frame (hf.2 x xb e xm)

theorem serialize_translated :
    Gen.tg3__serialize_string_array.body = NumberKind.serializeBody 319 := rfl

theorem serialize {depth kb ko : Nat} {key : Bytes} {es : List (Bytes × Value)}
    {blk : Block} {ptr : Val} {xs : List (Option Bytes)}
    (stack : StackPrefix m depth) (room : depth + 1 < 65536)
    (target : SetTarget m b o kb ko key es blk ptr ids)
    (fields : ∀ j v, xs[j]? = some v → Field m (stackSlot depth) src (q+j*16) v)
    (hs : m a = some src) (am : a ≠ allocMetaBlockId)
    (small : xs.length < 4294967296) (nonempty : xs.length ≠ 0)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.ptr kb ko))
    (h2 : lc 2 = some (.ptr a q)) (h3 : lc 3 = some (.int IntTy.u32 xs.length)) :
    ∃ l out r, ExS Gen.prog ⟨lc,m,false⟩ Gen.tg3__serialize_string_array.body
      (.ret (some r)) ⟨l,out,false⟩ ∧
      ((r = .int IntTy.i32 0 ∧ NumberKind.Failed m out (stackSlot depth) 0) ∨
       ∃ owned, SetPost out r b o (stackSlot depth) key es (.array (values xs)) owned) := by
  rw [serialize_translated]
  apply NumberKind.serialize_using 319 stack room target hs small nonempty _ h0 h1 h2 h3
  intro l t mz st hs' ne tm args
  have input : ∀ j v, xs[j]? = some v → Field mz t src (q+j*16) v := by
    intro j v hj
    have hf := fields j v hj
    cases v with
    | none => exact hf
    | some bytes =>
      obtain ⟨sb,off,len,data,hp,low,offLo,sbne,hm,rest⟩ := hf
      exact ⟨sb,off,len,data,hp,low,offLo,sbne,by simp [mz,t,sbne,hm],rest⟩
  exact call input st room hs' am ne small (blk := List.replicate 24 0)
    (by simp [mz]) (by simp) tm args

end StringArray
end GlTF.C.Proofs
