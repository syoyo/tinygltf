import GlTF.C.Proofs.T7Public
import GlTF.C.Proofs.T7Root
import GlTF.C.Proofs.T7NonFinite
import GlTF.C.Proofs.T7Options

/-! The model call and the two checks before stringification in 368. -/
namespace GlTF.C.Proofs.PublicWrite
open GlTF GlTF.C GlTF.Json Convert Convert.Record
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def diagnostic (code msg : Nat) := Stmt.seq (.sink [
  .var 1, .cast IntTy.u32 (.const (.int IntTy.i32 2)),
  .cast IntTy.u32 (.const (.int IntTy.i32 code)), .const (.ptr 4096 msg),
  .const .null, .cast IntTy.i64 (.un .neg IntTy.i32 (.const (.int IntTy.i32 1)))])
  (.ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 code)))))

def resultCode (code : Nat) := Outcome.ret (some (.int IntTy.u32 code))

variable {m : Mem} {l : Locals} {err model : Val} {b depth fuel wd images buffers : Nat}
  {v : Write.WModel}

theorem report {code msg : Nat} (he : l 1 = some err) (ok : errArg err)
    (codeOk : code = 50 ∨ code = 81 ∨ code = 80) :
    ExS Gen.prog ⟨l,m,false⟩ (diagnostic code msg) (resultCode code) ⟨l,m,false⟩ := by
  rcases codeOk with rfl | rfl | rfl <;>
    refine ExS.seq (ExS.sink (.cons (.var he)
      (.cons (.cast (v := .int IntTy.u32 2) (.const _) rfl)
      (.cons (.cast (v := .int IntTy.u32 _) (.const _) rfl)
      (.cons (.const _) (.cons (.const _) (.cons
        (.cast (v := .int IntTy.i64 18446744073709551615)
          (.un (v := .int IntTy.i32 4294967295) (.const _) rfl) rfl) .nil)))))) rfl ?_)
      (ExS.ret (.cast (.const _) rfl)) <;> simp [sinkOk,ok] <;> decide

def args : List Expr := [.var 0, .load (.int IntTy.i32) (.field (.var 4) 20),
  .load (.int IntTy.i32) (.field (.var 4) 12), .load (.int IntTy.i32) (.field (.var 4) 16), .var 6]

def buildTree (rest : Stmt) := Stmt.seq (.callS (some 10) 367 args)
  (.seq (.ite (missing 10) (diagnostic 50 7212) .skip)
    (.seq (.ite (.call 295 [.var 6]) (.seq (.call none 110 [.var 6]) (diagnostic 81 7251)) .skip)
      rest))

def stringify := Model.dropSeq 10 Gen.tg3_write_to_memory.body
theorem suffix : Model.dropSeq 7 Gen.tg3_write_to_memory.body = buildTree stringify := by rfl

def Failed (m out : Mem) (b code : Nat) :=
  (code = 50 ∨ code = 81) ∧ Preserved m out b b ∧ ∃ ids, Tree m out b .null ids

theorem checkTree {rest : Stmt} {P : Nat → Mem → Prop}
    (src : Model.Source m model b depth fuel wd images buffers v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+9 ≤ 65536) (cell : Cell m b)
    (he : l 1 = some err) (ok : errArg err) (root : l 6 = some (.ptr b 0))
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args (Model.inputs model b wd images buffers))
    (next : ∀ n, Post m n b (Write.toJson (wd != 0) (buffers != 0) v) true →
      StackPrefix n depth → valNonfinite (Write.toJson (wd != 0) (buffers != 0) v) = false →
      ∃ code loc out, ExS Gen.prog ⟨l.upd 10 (status true),n,false⟩ rest (resultCode code)
        ⟨loc,out,false⟩ ∧ P code out) :
    ∃ code loc out, ExS Gen.prog ⟨l,m,false⟩ (buildTree rest) (resultCode code)
      ⟨loc,out,false⟩ ∧ ((Failed m out b code ∧ (code = 81 → valNonfinite (Write.toJson (wd != 0) (buffers != 0) v))) ∨
        (P code out ∧ valNonfinite (Write.toJson (wd != 0) (buffers != 0) v) = false)) := by
  obtain ⟨flag,n,run,post,stack⟩ := Model.call_model (d := 10) src lit st room cell ev
  have herr : (l.upd 10 (status flag)) 1 = some err := by simp [he]
  have hr : (l.upd 10 (status flag)) 6 = some (.ptr b 0) := by simp [root]
  have hflag : (l.upd 10 (status flag)) 10 = some (status flag) := by simp
  cases flag with
  | false =>
    exact ⟨50,_,n,ExS.seq run (ExS.seq_ret (ExS.ite (bc := true)
      (.un (v := boolVal true) (.var hflag) rfl) rfl (report herr ok (.inl rfl)))),
      .inl ⟨⟨.inl rfl,post.1,post.2⟩,by intro h; contradiction⟩⟩
  | true =>
    let doc := Write.toJson (wd != 0) (buffers != 0) v
    obtain ⟨frame,ids,tree⟩ := post
    have tree' : Tree m n b doc ids := tree
    obtain ⟨_,body⟩ := json_tree_has_nonfinite_correct (lc := frameLocals [0] [.ptr b 0])
      (ro := true) tree'.val rfl
    have nf : EvE Gen.prog ⟨l.upd 10 (status true),n,false⟩ (.call 295 [.var 6])
        (boolVal (valNonfinite doc)) :=
      EvE.call (fn := Gen.tg3__json_tree_has_nonfinite) (.cons (.var hr) .nil) rfl rfl body
    have pass : ExS Gen.prog ⟨l.upd 10 (status true),n,false⟩
        (.ite (missing 10) (diagnostic 50 7212) .skip) .normal ⟨l.upd 10 (status true),n,false⟩ :=
      ExS.ite (bc := false) (.un (v := boolVal false) (.var hflag) rfl) rfl ExS.skip
    cases h : valNonfinite doc with
    | false =>
      rw [h] at nf
      obtain ⟨code,loc,out,ex,hp⟩ := next n ⟨frame,ids,tree⟩ stack h
      exact ⟨code,loc,out,ExS.seq run (ExS.seq pass (ExS.seq (ExS.ite (bc := false) nf rfl ExS.skip) ex)),.inr ⟨hp,rfl⟩⟩
    | true =>
      rw [h] at nf
      obtain ⟨out,free,empty,keep⟩ := dispose_call tree'.dispose (Nat.ne_of_lt cell.2.1) hr
      exact ⟨81,_,out,ExS.seq run (ExS.seq pass (ExS.seq_ret (ExS.ite (bc := true) nf rfl
        (ExS.seq free (report herr ok (.inr (.inl rfl))))))),
        .inl ⟨⟨.inr rfl,fun x live ne ne' hmeta => (keep x live ne).trans (frame x live ne ne' hmeta),[],empty⟩,fun _ => rfl⟩⟩

end GlTF.C.Proofs.PublicWrite
