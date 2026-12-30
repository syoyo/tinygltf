import GlTF.C.Proofs.T7Output

/-! Compose the public memory writer with tree construction, rendering,
    cleanup and publication. The binary branch has a separate continuation. -/
namespace GlTF.C.Proofs.PublicWrite
open GlTF GlTF.C GlTF.Json Convert Convert.Record
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

def binaryOutput := match Model.dropSeq 14 Gen.tg3_write_to_memory.body with
  | .ite _ yes _ => yes
  | _ => .skip

def chooseOutput := Stmt.ite (.load (.int IntTy.i32) (.field (.var 4) 4)) binaryOutput jsonOutput

def setLength := Stmt.set 9 (.load (.int IntTy.u64) (.index (.var 8) (.const (.int IntTy.i32 0)) 8))

theorem stringify_eq : stringify = .seq render (.seq (.call none 110 [.var 6])
    (.seq (.ite (missing 7) (diagnostic 50 7320) .skip) (.seq setLength chooseOutput))) := by rfl

def Written (p q : Nat) (bs : Block) (code : Nat) (out : Mem) :=
  ((code = 50 ∨ code = 81) ∧ Outputs out p q) ∨ (code = 0 ∧ Delivered out p q bs)

variable {orig m out : Mem} {p q b sz depth pretty : Nat} {v : Value} {fmt : Binary64 → Block}
  {model err opt : Val} {l : Locals} {ids : List Nat}

theorem Outputs.preserve (s : Outputs orig p q) (h : Preserved orig m b sz)
    (hb : stackBlockBase ≤ b) (hs : stackBlockBase ≤ sz) : Outputs m p q := by
  have := s.low
  have := s.low'
  exact s.keep (h _ (by simp [s.data]) (by omega) (by omega) (lowMeta s.low))
    (h _ (by simp [s.size]) (by omega) (by omega) (lowMeta s.low'))

theorem release (tree : Tree orig m b v ids) (root : l 6 = some (.ptr b 0)) :
    ∃ n, ExS Gen.prog ⟨l,m,false⟩ (.call none 110 [.var 6]) .normal ⟨l,n,false⟩ ∧
      (n b).isSome ∧ (∀ x, x ≠ b → x ∉ ids → n x = m x) := by
  obtain ⟨_,n,body,post⟩ := vfree_body_aux ids.length (frameLocals [0] [.ptr b 0])
    m b 0 v ids rfl (valAt_meta' tree.val) (vfree_ValAt_to_ValW' tree.val) (Nat.le_refl _)
  exact ⟨n,ExS.call (s := ⟨l,m,false⟩) (f := 110) (fn := Gen.tg3json_value_free) (.cons (.var root) .nil)
    rfl rfl body (.inl rfl),(Tree.live (orig := orig) ⟨post.1,by simp⟩),post.2.2.2.1⟩

structure Settings (m : Mem) (depth : Nat) (opt : Val) (pretty binary : Nat) : Prop where
  flags : ∃ a o blk, selected depth opt = .ptr a o ∧ m a = some blk ∧
    a ≠ stackSlot (depth+1) ∧ a ≠ stackSlot (depth+2) ∧ a ≠ allocMetaBlockId ∧
    Fld32 blk (o+0) pretty ∧ Fld32 blk (o+4) binary

theorem Printable.keep (print : Printable orig v fmt pretty) (fr : Preserved orig m b b)
    (hb : stackBlockBase ≤ b) : Printable m v fmt pretty := by
  obtain ⟨lit,fmtEq,fit,rank,size⟩ := print
  have ne : 4096 ≠ b := Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hb)
  exact ⟨(fr _ (by simp [lit]) ne ne (by decide)).trans lit,fmtEq,fit,rank,size⟩

def OutputStep (orig : Mem) (depth p q binary : Nat) (model err opt : Val) (bs : Block)
    (P : Nat → Mem → Prop) :=
  ∀ (y : Mem) (l : Locals) (tmp : Nat) (data : Block),
    StackPrefix y (depth+3) → Preserved orig y (stackSlot (depth+1)) (stackSlot (depth+2)) →
    Outputs y p q → y tmp = some data → data.take bs.length = bs → Fresh orig tmp →
    tmp ≠ p → tmp ≠ q → l 0 = some model → l 1 = some err → l 2 = some (.ptr p 0) →
    l 3 = some (.ptr q 0) → l 4 = some (selected depth opt) → l 7 = some (.ptr tmp 0) →
    l 9 = some (.int IntTy.u64 bs.length) →
    EvE Gen.prog ⟨l,y,false⟩ (.load (.int IntTy.i32) (.field (.var 4) 4)) (.int IntTy.i32 binary) →
    ∃ code loc out, ExS Gen.prog ⟨l,y,false⟩ chooseOutput (resultCode code) ⟨loc,out,false⟩ ∧ P code out

theorem renderFinish {binary : Nat} {P : Nat → Mem → Prop} (slots : Outputs orig p q) (errOk : errArg err)
    (cap : Room orig (stackSlot (depth+2)) 8) (room : depth+10 ≤ 65536)
    (settings : Settings orig depth opt pretty binary)
    (print : Printable orig v fmt pretty)
    (oom : ∀ out, Outputs out p q → P 50 out)
    (next : OutputStep orig depth p q binary model err opt (text fmt pretty v) P) :
    Finish orig depth model err (.ptr p 0) (.ptr q 0) opt v P := by
  intro n lc post stack _ hmodel he hp hq ho hr hs
  rw [stringify_eq]
  let b := stackSlot (depth+1)
  let sz := stackSlot (depth+2)
  have hb : stackBlockBase ≤ b := (stackSlot_bounds (by omega)).1
  have high : stackBlockBase ≤ sz := (stackSlot_bounds (by omega)).1
  have nm : sz ≠ allocMetaBlockId := Nat.ne_of_lt (stackSlot_bounds (by omega)).2.2
  have ne : sz ≠ b := by simp [sz,b,stackSlot]
  obtain ⟨frame,ids,tree⟩ := post
  obtain ⟨a,o,blk,ptr,hm,ab,asz,am,mode,bin⟩ := settings.flags
  rw [ptr] at ho
  have hn := (frame a (by simp [hm]) ab ab am).trans hm
  obtain ⟨lenblk,hl,hlen⟩ := cap
  have capn : Room n sz 8 := ⟨_,(frame sz (by simp [sz,hl]) ne ne nm).trans hl,hlen⟩
  obtain ⟨r,x,run,empty,keep,hx⟩ := renderCall stack (by omega) (v := v) tree capn high nm hr hs
    (flag ho hn mode) (print.keep frame hb)
  let l := lc.upd 7 r
  have root : l 6 = some (.ptr b 0) := by simp [l,b,hr]
  obtain ⟨y,free,liveRoot,fr⟩ := release (tree.keep high ne.symm keep) root
  have saved : Preserved orig y b sz := by
    intro i live ib isz im
    have origEq := frame i live ib ib im
    have live' : (n i).isSome := by rw [origEq]; exact live
    exact (fr i ib (fun h => by simp [(tree.fresh i h).2] at live)).trans
      ((keep i live' isz isz im).trans origEq)
  have slots' := slots.preserve saved hb high
  have h7 : l 7 = some r := by simp [l]
  have h1 : l 1 = some err := by simp [l,he]
  rcases hx with ⟨rfl,_⟩ | ⟨⟨d,data,rfl,hd,tk,low,fresh⟩,hlen⟩
  · exact ⟨50,l,y,ExS.seq run (ExS.seq free (ExS.seq_ret (ExS.ite (bc := true)
      (evLnotNull (.var h7)) rfl (report h1 errOk (.inl rfl))))),oom y slots'⟩
  obtain ⟨lb,hxlen,fld⟩ := hlen
  have hylen : y sz = some lb := (fr sz ne (fun h => Nat.not_lt_of_ge high (tree.fresh _ h).1)).trans hxlen
  have hydata := (fr d (by omega) (fun h => by simpa [fresh] using tree.val.ids_live d h)).trans hd
  have idx : EvE Gen.prog ⟨l,y,false⟩ (.index (.var 8) (.const (.int IntTy.i32 0)) 8) (.ptr sz 0) :=
    EvE.index (pb := .ptr sz 0) (.var (by simp [l,hs,sz])) (.const _) (by
      change ptrAdd y (.ptr sz 0) 0 = _
      simp [ptrAdd,hylen])
  have length := ExS.set (i := 9) (evLoadFld idx hylen fld)
  let ll := l.upd 9 (.int IntTy.u64 (text fmt pretty v).length)
  have hy := (saved a (by simp [hm]) ab asz am).trans hm
  have test := flag (a := a) (o := o) (l := ll) (by simp [ll,l,ho]) hy bin
  have sn := slots.preserve frame hb hb
  have dp : d ≠ p := by intro e; simp [e,sn.data] at fresh
  have dq : d ≠ q := by intro e; simp [e,sn.size] at fresh
  have sy : StackPrefix y (depth+3) := by
    refine ⟨stack.bound,?_,?_⟩
    · intro i hi
      by_cases ib : stackSlot i = b
      · rw [ib]; exact liveRoot
      by_cases iz : stackSlot i = sz
      · rw [iz,hylen]; rfl
      have bounds := stackSlot_bounds (i := i) (by omega)
      have diff := fr (stackSlot i) ib (fun h => Nat.not_lt_of_ge bounds.1 (tree.fresh _ h).1)
      rw [diff,keep _ (stack.used i hi) iz iz (Nat.ne_of_lt bounds.2.2)]
      exact stack.used i hi
    · intro i hi cap
      have bounds := stackSlot_bounds cap
      have ib : stackSlot i ≠ b := by simp [b,stackSlot]; omega
      exact (fr _ ib (fun h => Nat.not_lt_of_ge bounds.1 (tree.fresh _ h).1)).trans
        (empty _ bounds.1 (stack.free i hi cap))
  obtain ⟨code,loc,out,ex,result⟩ := next y ll d data sy saved slots' hydata tk
    (frame.lift hb hb ⟨low,fresh⟩) dp dq (by simp [ll,l,hmodel]) (by simp [ll,h1])
    (by simp [ll,l,hp]) (by simp [ll,l,hq]) (by simp [ll,l,ho,ptr]) (by simp [ll,h7]) (by simp [ll]) test
  exact ⟨code,loc,out,ExS.seq run (ExS.seq free (ExS.seq
    (ExS.ite (bc := false) (evLnotPtr (.var h7)) rfl ExS.skip) (ExS.seq length ex))),result⟩

theorem jsonFinish (slots : Outputs orig p q) (errOk : errArg err)
    (cap : Room orig (stackSlot (depth+2)) 8) (room : depth+10 ≤ 65536)
    (settings : Settings orig depth opt pretty 0)
    (print : Printable orig v fmt pretty) :
    Finish orig depth model err (.ptr p 0) (.ptr q 0) opt v (fun code out => Written p q (text fmt pretty v) code out ∧ code ≠ 81) := by
  refine renderFinish slots errOk cap room settings print (fun _ h => ⟨.inl ⟨.inl rfl,h⟩,by decide⟩) ?_
  intro y l tmp data _ _ sy ht tk fresh dp dq _ he hp hq _ h7 h9 test
  obtain ⟨code,loc,out,ex,_,result⟩ := jsonResult sy ht tk fresh.1 dp dq he errOk hp hq h7 h9
  exact ⟨code,loc,out,ExS.ite (bc := false) test rfl ex,result.imp_left (fun h => ⟨.inl h.1,h.2⟩),by rcases result with h|h <;> omega⟩

def initial (m : Mem) (depth p q : Nat) (opt : Val) :=
  ready m depth (.ptr p 0) (.ptr q 0) opt

theorem initialSlots (low : p < stackBlockBase) (low' : q < stackBlockBase)
    (ne : p ≠ q) (ps : ∃ blk, m p = some blk ∧ blk.length = 8)
    (qs : ∃ blk, m q = some blk ∧ blk.length = 8) (depth : Nat) (opt : Val) :
    Outputs (initial m depth p q opt) p q ∧ Room (initial m depth p q opt) (stackSlot (depth+2)) 8 := by
  obtain ⟨x,hp,sx⟩ := ps
  obtain ⟨y,hq,sy⟩ := qs
  have neq {a : Nat} (h : a < stackBlockBase) (i : Nat) : a ≠ stackSlot i := by unfold stackSlot; omega
  have sp : stack m depth p = some x := by simp [stack,neq low,hp]
  have sq : stack m depth q = some y := by simp [stack,neq low',hq]
  have slot : prepared m depth (.ptr p 0) (.ptr q 0) (stackSlot (depth+2)) = some (List.replicate 8 0) := by
    unfold prepared
    rw [onStack low',onStack low]
    simp [stack]
  have dp : prepared m depth (.ptr p 0) (.ptr q 0) p = some emptySlot := by
    simp [prepared,clear,sp,sq,ne,ne.symm,emptySlot,List.drop_of_length_le (Nat.le_of_eq sx)]
  have dq : prepared m depth (.ptr p 0) (.ptr q 0) q = some emptySlot := by
    simp [prepared,clear,sp,sq,ne.symm,emptySlot,List.drop_of_length_le (Nat.le_of_eq sy)]
  refine ⟨⟨?_,?_,low,low',ne⟩,List.replicate 8 0,?_,by simp⟩ <;>
    unfold initial ready configured <;> split <;>
    simp [neq low,neq low',dp,dq,slot,show stackSlot (depth+2) ≠ stackSlot depth by simp [stackSlot]]

theorem settingsDefault (m : Mem) (depth p q : Nat) (room : depth < 65536) :
    Settings (initial m depth p q .null) depth .null 1 0 := by
  refine ⟨stackSlot depth,0,WriteOptions.bytes {},rfl,?_,?_,?_,?_,?_,?_⟩
  · simp [initial,ready,configured]
  · simp [stackSlot]
  · simp [stackSlot]
  · exact Nat.ne_of_lt (stackSlot_bounds room).2.2
  · exact ⟨by decide,rfl,by decide⟩
  · exact ⟨by decide,rfl,by decide⟩

variable {wd images buffers fuel : Nat} {doc : Write.WModel}

theorem write_json (input : Input m depth fuel wd images buffers model err (.ptr p 0) (.ptr q 0) opt doc)
    (low : p < stackBlockBase) (low' : q < stackBlockBase) (ne : p ≠ q)
    (ps : ∃ blk, m p = some blk ∧ blk.length = 8) (qs : ∃ blk, m q = some blk ∧ blk.length = 8)
    (settings : Settings (initial m depth p q opt) depth opt pretty 0)
    (print : Printable (initial m depth p q opt) (Write.toJson (wd != 0) (buffers != 0) doc) fmt pretty) :
    ∃ code out K, (∀ n, K ≤ n → callFunc Gen.prog n 368 [model,err,.ptr p 0,.ptr q 0,opt] m =
      .ok (some (.int IntTy.u32 code),out)) ∧
      Written p q (text fmt pretty (Write.toJson (wd != 0) (buffers != 0) doc)) code out ∧
      (code = 81 → valNonfinite (Write.toJson (wd != 0) (buffers != 0) doc) = true) ∧
      (code = 0 → valNonfinite (Write.toJson (wd != 0) (buffers != 0) doc) = false) := by
  obtain ⟨slots,cap⟩ := initialSlots low low' ne ps qs depth opt
  have room := input.room
  obtain ⟨code,out,K,run,h⟩ := write input (jsonFinish slots input.errors cap (by omega) settings print)
  refine ⟨code,out,K,run,?_⟩
  rcases h with ⟨fail, imp⟩ | ⟨⟨⟨w, ne81⟩, nfFalse⟩⟩
  · have hb : stackBlockBase ≤ stackSlot (depth+1) := (stackSlot_bounds (by omega)).1
    refine ⟨.inl ⟨fail.1,slots.preserve fail.2.1 hb hb⟩,imp,?_⟩
    intro h0
    rcases fail.1 with h50 | h81 <;> omega
  · exact ⟨w,fun h81 => absurd h81 ne81,fun _ => nfFalse⟩

end GlTF.C.Proofs.PublicWrite
