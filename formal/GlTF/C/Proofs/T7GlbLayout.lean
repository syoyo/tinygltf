import GlTF.C.Proofs.T7GlbAlloc

/-! Layout and overflow handling in the binary branch of 368. -/
namespace GlTF.C.Proofs.PublicWrite
open GlTF GlTF.C Convert
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def use64 := Expr.load (.int IntTy.i32) (.field (.var 4) 8)
def overflowMsg := Expr.cond use64 (.const (.ptr 4096 7352)) (.const (.ptr 4096 7378))
def overflow := Stmt.seq (.freeAny (.var 7)) (.seq (.sink [
  .var 1,.cast IntTy.u32 (.const (.int IntTy.i32 2)),.cast IntTy.u32 (.const (.int IntTy.i32 80)),
  overflowMsg,.const .null,.cast IntTy.i64 (.un .neg IntTy.i32 (.const (.int IntTy.i32 1)))])
  (.ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 80))))))
def layoutBad := Expr.lor (missing 10) (.bin .ne (some IntTy.u64) (.var 13) (.var 13))
def totalPtr := Expr.index (.var 12) (.const (.int IntTy.i32 0)) 8
def layoutArgs := [Expr.var 9,.var 16,.cond use64 (.const (.int IntTy.i32 1))
  (.const (.int IntTy.i32 0)),.var 11,.var 12]
def getTotal := Stmt.set 13 (.load (.int IntTy.u64) totalPtr)
def makeLayout := Stmt.seq (.call (some 10) 3 layoutArgs)
  (.seq getTotal (.seq (.ite layoutBad overflow .skip) allocateGlb))

variable {m : Mem} {l : Locals} {p q tmp a t total : Nat} {js bin blk : Block}
  {bv err : Val} {wide : Bool}

theorem totalAddr (ht : l 12 = some (.ptr t 0)) (hm : m t = some blk) :
    EvE Gen.prog ⟨l,m,false⟩ totalPtr (.ptr t 0) :=
  EvE.index (.var ht) (.const _) (by change ptrAdd m (.ptr t 0) 0 = _; simp [ptrAdd,hm])

theorem totalRead (ht : l 12 = some (.ptr t 0))
    (hm : m t = some (splice emptySlot 0 (encodeLE 8 total))) (bound : total < 18446744073709551616) :
    ExS Gen.prog ⟨l,m,false⟩ getTotal .normal ⟨l.upd 13 (.int IntTy.u64 total),m,false⟩ := by
  have eq : splice emptySlot 0 (encodeLE 8 total) = encodeLE 8 total := by
    simp [splice,encodeLE_length,emptySlot]
  rw [eq] at hm
  exact ExS.set (evLoadFld (totalAddr ht hm) hm
    ⟨by simp [encodeLE_length],by simp [List.take_of_length_le (show (encodeLE 8 total).length ≤ 8 by simp)],bound⟩)

theorem reportOverflow (he : l 1 = some err) (ok : errArg err)
    (ht : l 7 = some (.ptr tmp 0)) (hm : m tmp = some blk) (low : tmp < stackBlockBase)
    (ev : EvE Gen.prog ⟨l,m.erase tmp,false⟩ use64 (.int IntTy.i32 (b2n wide))) :
    ExS Gen.prog ⟨l,m,false⟩ overflow (resultCode 80) ⟨l,m.erase tmp,false⟩ := by
  have msg : EvE Gen.prog ⟨l,m.erase tmp,false⟩ overflowMsg
      (.ptr 4096 (if wide then 7352 else 7378)) := by
    cases wide
    · exact .cond (bc := false) ev rfl (.const _)
    · exact .cond (bc := true) ev rfl (.const _)
  refine ExS.seq (ExS.freeAny (.var ht) rfl (lowMeta low) hm)
    (ExS.seq (ExS.sink (.cons (.var he)
      (.cons (.cast (v := .int IntTy.u32 2) (.const _) rfl)
      (.cons (.cast (v := .int IntTy.u32 80) (.const _) rfl)
      (.cons msg (.cons (.const _) (.cons
        (.cast (v := .int IntTy.i64 18446744073709551615)
          (.un (v := .int IntTy.i32 4294967295) (.const _) rfl) rfl) .nil)))))) rfl ?_)
      (ExS.ret (.cast (.const _) rfl)))
  simp [sinkOk,ok]; decide

theorem layoutResult {ob oo : Nat}
    (payload : Payload m p q tmp js bin bv) (vars : PackVars l p q tmp a js bin bv err)
    (ok : errArg err) (ht : l 12 = some (.ptr t 0))
    (ha : m a = some (List.replicate 48 0)) (hm : m t = some emptySlot)
    (high : stackBlockBase ≤ a) (high' : stackBlockBase ≤ t) (nm : a ≠ allocMetaBlockId)
    (ne : a ≠ t) (hj : js.length < 18446744073709551616) (hk : bin.length < 18446744073709551616)
    (ho : l 4 = some (.ptr ob oo)) (hop : m ob = some blk)
    (oa : ob ≠ a) (ot : ob ≠ t) (od : ob ≠ tmp) (mode : Fld32 blk (oo+8) (b2n wide)) :
    ∃ code loc out, ExS Gen.prog ⟨l,m,false⟩ makeLayout (resultCode code) ⟨loc,out,false⟩ ∧
      GlbResult p q (Write.glbBytes js bin wide) code out := by
  let args := [Val.int IntTy.u64 js.length,.int IntTy.u64 bin.length,.int IntTy.i32 (b2n wide),
    .ptr a 0,.ptr t 0]
  have cond : EvE Gen.prog ⟨l,m,false⟩ (.cond use64 (.const (.int IntTy.i32 1))
      (.const (.int IntTy.i32 0))) (.int IntTy.i32 (b2n wide)) := by
    have ev := flag ho hop mode
    cases wide
    · exact .cond (bc := false) ev rfl (.const _)
    · exact .cond (bc := true) ev rfl (.const _)
  have ev : EvArgs Gen.prog ⟨l,m,false⟩ layoutArgs args :=
    .cons (.var vars.hj) (.cons (.var vars.hk) (.cons cond (.cons (.var vars.ha) (.cons (.var ht) .nil))))
  obtain ⟨s,body,frame,fail,success⟩ := glb_layout_refines (frameLocals [0,1,2,3,4] args)
    m js.length bin.length wide a t _ _ rfl rfl rfl rfl rfl ha hm (by simp) (by decide) ne hj hk
  have run := ExS.call_dst (fn := Gen.tg3__glb_layout) (f := 3) (d := 10) ev rfl rfl body
  have hn : Payload s.mem p q tmp js bin bv := payload.keep (fun i lo _ =>
    frame i (by omega) (by omega))
  cases h : Glb.layout js.length bin.length wide with
  | none =>
    rw [h] at run
    let lc := l.upd 10 (.int IntTy.i32 0)
    let ll := lc.upd 13 (.int IntTy.u64 0)
    have read := totalRead (l := lc) (by simp [lc,ht]) (fail h) (by decide)
    have test : EvE Gen.prog ⟨ll,s.mem,false⟩ layoutBad (boolVal true) :=
      .lor_true (.un (va := .int IntTy.i32 0) (v := boolVal true) (.var (by simp [ll,lc])) rfl) rfl
    obtain ⟨data,hd,_⟩ := hn.data
    have eo : (s.mem.erase tmp) ob = some blk := by simp [Mem.erase,od,frame ob oa ot,hop]
    have msg := reportOverflow (l := ll) (by simp [ll,lc,vars.he]) ok
      (by simp [ll,lc,vars.ht]) hd hn.safe (flag (o := oo) (by simp [ll,lc,ho]) eo mode)
    exact ⟨80,ll,_,ExS.seq run (ExS.seq read (ExS.seq_ret (ExS.ite (bc := true) test rfl msg))),
      .inl ⟨.inr ⟨rfl,by simp [Write.glbBytes,h]⟩,hn.slots.keep
        (by simp [Mem.erase,hn.tp.symm]) (by simp [Mem.erase,hn.tq.symm])⟩⟩
  | some pair =>
    obtain ⟨f,total⟩ := pair
    rw [h] at run
    obtain ⟨hf,size⟩ := success f total h
    have bound := (layoutFacts h).bounds.1
    let lc := l.upd 10 (.int IntTy.i32 1)
    let ll := lc.upd 13 (.int IntTy.u64 total)
    have read := totalRead (l := lc) (by simp [lc,ht]) size bound
    have val : ll 13 = some (.int IntTy.u64 total) := by simp [ll]
    have test : EvE Gen.prog ⟨ll,s.mem,false⟩ layoutBad (boolVal false) := by
      have eq := evalBin_ne_u64 total total bound bound
      simp only [ne_eq,not_true_eq_false,decide_false] at eq
      exact .lor_false (.un (va := .int IntTy.i32 1) (v := boolVal false)
        (.var (by simp [ll,lc])) rfl) rfl (.bin (.var val) (.var val) eq) rfl
    have vars' : PackVars ll p q tmp a js bin bv err := by
      constructor <;> simp [ll,lc,vars.he,vars.hp,vars.hq,vars.ht,vars.hj,vars.ha,vars.hv,vars.hk]
    obtain ⟨code,loc,out,ex,post⟩ := allocateResult hn vars' ok hf nm val h
    exact ⟨code,loc,out,ExS.seq run (ExS.seq read (ExS.seq (ExS.ite (bc := false) test rfl ExS.skip) ex)),post⟩

end GlTF.C.Proofs.PublicWrite
