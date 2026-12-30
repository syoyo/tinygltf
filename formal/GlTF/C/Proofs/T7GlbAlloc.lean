import GlTF.C.Proofs.T7GlbChunks

namespace GlTF.C.Proofs.PublicWrite
open GlTF GlTF.C GlTF.C.Alloc Convert
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def allocateGlb := Stmt.seq (.alloc (some 17) (.var 13))
  (.seq (.ite (missing 17) (.seq (.freeAny (.var 7)) (diagnostic 50 7442)) .skip) pack)

def GlbResult (p q : Nat) (expected : Option Block) (code : Nat) (out : Mem) :=
  ((code = 50 ∨ (code = 80 ∧ expected = none)) ∧ Outputs out p q) ∨
    (code = 0 ∧ ∃ bs, expected = some bs ∧ Delivered out p q bs)

structure Payload (m : Mem) (p q tmp : Nat) (js bin : Block) (bv : Val) : Prop where
  slots : Outputs m p q
  data : ∃ blk, m tmp = some blk ∧ blk.take js.length = js
  safe : tmp < stackBlockBase
  tp : tmp ≠ p
  tq : tmp ≠ q
  binAt : BinAt m bv bin

structure PackVars (l : Locals) (p q tmp a : Nat) (js bin : Block) (bv err : Val) : Prop where
  he : l 1 = some err
  hp : l 2 = some (.ptr p 0)
  hq : l 3 = some (.ptr q 0)
  ht : l 7 = some (.ptr tmp 0)
  hj : l 9 = some (.int IntTy.u64 js.length)
  ha : l 11 = some (.ptr a 0)
  hv : l 15 = some bv
  hk : l 16 = some (.int IntTy.u64 bin.length)

variable {m n : Mem} {l : Locals} {p q tmp a total : Nat} {js bin tail : Block}
  {bv err : Val} {wide : Bool} {f : Glb.Frame}

theorem Payload.keep (h : Payload m p q tmp js bin bv)
    (fr : ∀ i, i < stackBlockBase → (m i).isSome → n i = m i) : Payload n p q tmp js bin bv := by
  obtain ⟨slots,⟨blk,hm,tk⟩,low,tp,tq,b⟩ := h
  exact ⟨slots.keep (fr p slots.low (by simp [slots.data])) (fr q slots.low' (by simp [slots.size])),
    ⟨blk,(fr tmp low (by simp [hm])).trans hm,tk⟩,low,tp,tq,b.keep fr⟩

theorem allocateResult (payload : Payload m p q tmp js bin bv)
    (vars : PackVars l p q tmp a js bin bv err) (ok : errArg err)
    (frame : m a = some (frameBytes f tail)) (nm : a ≠ allocMetaBlockId)
    (size : l 13 = some (.int IntTy.u64 total))
    (layout : Glb.layout js.length bin.length wide = some (f,total)) :
    ∃ code loc out, ExS Gen.prog ⟨l,m,false⟩ allocateGlb (resultCode code) ⟨loc,out,false⟩ ∧
      GlbResult p q (Write.glbBytes js bin wide) code out := by
  obtain ⟨id,n,hal⟩ := string_alloc_result m total
  have run := exs_alloc_dst (d := 17) (EvE.var (s := ⟨l,m,false⟩) (i := 13) size) hal
  obtain ⟨data,hm,tk⟩ := payload.data
  cases id with
  | none =>
    have eq := allocStep_failure hal
    subst n
    have h : (l.upd 17 .null) 17 = some .null := by simp
    refine ⟨50,_,_,ExS.seq run (ExS.seq_ret (ExS.ite (bc := true) (evLnotNull (.var h)) rfl
      (ExS.seq (ExS.freeAny (.var (by simp [vars.ht])) rfl (lowMeta payload.safe) hm)
        (report (by simp [vars.he]) ok (.inl rfl))))),
      .inl ⟨.inl rfl,payload.slots.keep (by simp [Mem.erase,payload.tp.symm])
        (by simp [Mem.erase,payload.tq.symm])⟩⟩
  | some d =>
    obtain ⟨fresh,low,_⟩ := allocStep_success hal
    have dest := (allocStep_success_block hal).2.2
    have dp : d ≠ p := by intro e; simp [e,payload.slots.data] at fresh
    have dq : d ≠ q := by intro e; simp [e,payload.slots.size] at fresh
    have dt : d ≠ tmp := by intro e; simp [e,hm] at fresh
    have ad : a ≠ d := by intro e; simp [← e,frame] at fresh
    have buf : ∀ o, bv ≠ .ptr d o := by
      intro o e
      rcases payload.binAt with ⟨_,null⟩ | ⟨s,t,blk,eq,_,h,_⟩
      · simp [null] at e
      · rw [e] at eq; cases eq; simp [h] at fresh
    have hn : Payload n p q tmp js bin bv := payload.keep (fun i lo live =>
      allocStep_success_other hal (lowMeta lo) (by intro e; simp [e,fresh] at live))
    let lc := l.upd 17 (.ptr d 0)
    have hd : lc 17 = some (.ptr d 0) := by simp [lc]
    have source := (allocStep_success_other hal (lowMeta hn.safe) dt.symm).trans hm
    obtain ⟨loc,out,ex,post,_⟩ := packResult (l := lc) layout hn.slots dest low
      ((allocStep_success_other hal nm ad).trans frame) ad source tk hn.safe dp dq hn.tp hn.tq dt
      hn.binAt buf (by simp [lc,vars.hp]) (by simp [lc,vars.hq]) (by simp [lc,vars.ht])
      (by simp [lc,vars.hj]) (by simp [lc,vars.ha]) (by simp [lc,size]) (by simp [lc,vars.hv])
      (by simp [lc,vars.hk]) hd
    exact ⟨0,loc,out,ExS.seq run (ExS.seq (ExS.ite (bc := false) (evLnotPtr (.var hd)) rfl ExS.skip)
      ex),.inr ⟨rfl,_,containerSpec layout,post⟩⟩

end GlTF.C.Proofs.PublicWrite
