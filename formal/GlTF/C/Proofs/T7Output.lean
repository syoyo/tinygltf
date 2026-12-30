import GlTF.C.Proofs.T7Render

/-! Publishing output and releasing the intermediate JSON string in 368. -/
namespace GlTF.C.Proofs.PublicWrite
open GlTF GlTF.C GlTF.C.Alloc Convert
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def emptySlot := encodeLE 8 0

structure Outputs (m : Mem) (p q : Nat) : Prop where
  data : m p = some emptySlot
  size : m q = some emptySlot
  low : p < stackBlockBase
  low' : q < stackBlockBase
  distinct : p ≠ q

def Delivered (out : Mem) (p q : Nat) (bs : Block) :=
  ∃ d, d < stackBlockBase ∧ d ≠ p ∧ d ≠ q ∧ out d = some bs ∧
    out p = some (encodeLE 8 (ptrPack (.ptr d 0))) ∧ out q = some (encodeLE 8 bs.length)

def publish (data len : Nat) := Stmt.seq (.freeAny (.var 7))
  (.seq (.store .ptr (.var 2) (.var data))
    (.seq (.store (.int IntTy.u64) (.var 3) (.var len))
      (.ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 0)))))))

def jsonOutput := Stmt.seq (.alloc (some 18) (.var 9))
  (.seq (.ite (missing 18) (.seq (.freeAny (.var 7)) (diagnostic 50 7468)) .skip)
    (.seq (.memcpy (.var 18) (.var 7) (.var 9)) (publish 18 9)))

variable {m n : Mem} {l : Locals} {p q d tmp data len : Nat} {bs blk : Block} {err : Val}

theorem Outputs.keep (h : Outputs m p q) (hp : n p = m p) (hq : n q = m q) : Outputs n p q :=
  ⟨hp.trans h.data,hq.trans h.size,h.low,h.low',h.distinct⟩

theorem publishResult (slots : Outputs m p q) (low : d < stackBlockBase)
    (hd : m d = some bs) (ht : m tmp = some blk) (safe : tmp < stackBlockBase)
    (dp : d ≠ p) (dq : d ≠ q) (tp : tmp ≠ p) (tq : tmp ≠ q) (dt : d ≠ tmp)
    (lp : l 2 = some (.ptr p 0)) (lq : l 3 = some (.ptr q 0))
    (ltmp : l 7 = some (.ptr tmp 0)) (ld : l data = some (.ptr d 0))
    (ln : l len = some (.int IntTy.u64 bs.length)) :
    ∃ out, ExS Gen.prog ⟨l,m,false⟩ (publish data len) (resultCode 0) ⟨l,out,false⟩ ∧
      Delivered out p q bs ∧ out tmp = none := by
  let ptr := encodeLE 8 (ptrPack (.ptr d 0))
  let n := (m.erase tmp).upd p ptr
  have hp : m.erase tmp p = some emptySlot := by simp [Mem.erase,tp.symm,slots.data]
  have hq : n q = some emptySlot := by simp [n,Mem.erase,tq.symm,slots.distinct.symm,slots.size]
  have sp : store (m.erase tmp) .ptr (.ptr p 0) (.ptr d 0) = .ok n := by
    simp [store,writeBytes,hp,n,ptr,emptySlot,encodeLE_length,List.drop_of_length_le]
  have sq : store n (.int IntTy.u64) (.ptr q 0) (.int IntTy.u64 bs.length) =
      .ok (n.upd q (encodeLE 8 bs.length)) := by
    simp [store,writeBytes,hq,emptySlot,show IntTy.u64.bytes = 8 by rfl,encodeLE_length,List.drop_of_length_le]
  refine ⟨_,ExS.seq (ExS.freeAny (.var ltmp) rfl (lowMeta safe) ht)
    (ExS.seq (ExS.store (.var lp) (.var ld) rfl sp)
      (ExS.seq (ExS.store (.var lq) (.var ln) rfl sq) (ExS.ret (.cast (.const _) rfl)))),
    ⟨d,low,dp,dq,?_,?_,?_⟩,?_⟩ <;> simp [n,Mem.erase,dp,dq,dt,hd,slots.distinct,ptr,tp,tq]

theorem jsonResult (slots : Outputs m p q) (ht : m tmp = some blk)
    (tk : blk.take bs.length = bs) (safe : tmp < stackBlockBase)
    (tp : tmp ≠ p) (tq : tmp ≠ q)
    (he : l 1 = some err) (ok : errArg err)
    (lp : l 2 = some (.ptr p 0)) (lq : l 3 = some (.ptr q 0))
    (ltmp : l 7 = some (.ptr tmp 0)) (ln : l 9 = some (.int IntTy.u64 bs.length)) :
    ∃ code loc out, ExS Gen.prog ⟨l,m,false⟩ jsonOutput (resultCode code) ⟨loc,out,false⟩ ∧
      out tmp = none ∧ ((code = 50 ∧ Outputs out p q) ∨ (code = 0 ∧ Delivered out p q bs)) := by
  obtain ⟨id,n,hal⟩ := string_alloc_result m bs.length
  have run := exs_alloc_dst (d := 18) (EvE.var (s := ⟨l,m,false⟩) (i := 9) ln) hal
  cases id with
  | none =>
    have eq := allocStep_failure hal
    subst n
    have h : (l.upd 18 .null) 18 = some .null := by simp
    refine ⟨50,_,_,ExS.seq run (ExS.seq_ret (ExS.ite (bc := true) (evLnotNull (.var h)) rfl
      (ExS.seq (ExS.freeAny (.var (by simp [ltmp])) rfl (lowMeta safe) ht)
        (report (by simp [he]) ok (.inl rfl))))),by simp [Mem.erase],
      .inl ⟨rfl,slots.keep (by simp [Mem.erase,tp.symm]) (by simp [Mem.erase,tq.symm])⟩⟩
  | some d =>
    obtain ⟨fresh,low,_⟩ := allocStep_success hal
    have dest := (allocStep_success_block hal).2.2
    have dp : d ≠ p := by intro e; simp [e,slots.data] at fresh
    have dq : d ≠ q := by intro e; simp [e,slots.size] at fresh
    have dt : d ≠ tmp := by intro e; simp [e,ht] at fresh
    have source := (allocStep_success_other hal (lowMeta safe) dt.symm).trans ht
    have bound : bs.length ≤ blk.length := by
      have := congrArg List.length tk
      simp at this; omega
    let lc := l.upd 18 (.ptr d 0)
    have hd : lc 18 = some (.ptr d 0) := by simp [lc]
    have h7 : lc 7 = some (.ptr tmp 0) := by simp [lc,ltmp]
    have h9 : lc 9 = some (.int IntTy.u64 bs.length) := by simp [lc,ln]
    have copy : memcpyMem n (.ptr d 0) (.ptr tmp 0) bs.length = .ok (n.upd d bs) := by
      simp [memcpyMem,dt,readBytes,source,bound,tk,writeBytes,dest]
    have slots' : Outputs (n.upd d bs) p q :=
      slots.keep (by simp [dp.symm,allocStep_success_other hal (lowMeta slots.low) dp.symm])
        (by simp [dq.symm,allocStep_success_other hal (lowMeta slots.low') dq.symm])
    obtain ⟨out,ex,post,freed⟩ := publishResult (blk := blk) slots' low (by simp) (by simp [dt.symm,source]) safe
      dp dq tp tq dt (by simp [lc,lp]) (by simp [lc,lq]) h7 hd h9
    exact ⟨0,lc,out,ExS.seq run (ExS.seq (ExS.ite (bc := false) (evLnotPtr (.var hd)) rfl ExS.skip)
      (ExS.seq (ExS.memcpy (.var hd) (.var h7) (.var h9) rfl copy) ex)),freed,.inr ⟨rfl,post⟩⟩

end GlTF.C.Proofs.PublicWrite
