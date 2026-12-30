import GlTF.C.Proofs.T7Scalar

/-! Model-writer string setters, including allocation failure before ownership transfer. -/
namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.C.Alloc
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

variable {m : Mem} {lc : Locals} {depth b o kb ko sb so len : Nat} {p : Val}
  {key : Bytes} {es : List (Bytes × Value)} {blk src : Block} {ptr : Val} {ids : List Nat}

structure StringSource (m : Mem) (p : Val) (sb so len : Nat) (src : Block) : Prop where
  address : p = .ptr sb so ∨ (p = .null ∧ sb = 4096 ∧ so = 5375 ∧ len = 0)
  block : m sb = some src
  space : so + len ≤ src.length
  notMeta : sb ≠ allocMetaBlockId
  size : len + 1 < 18446744073709551616

def StringSetPost (m out : Mem) (r : Val) (b o t : Nat) (key : Bytes)
    (es : List (Bytes × Value)) (bytes : Bytes) : Prop :=
  (r = .int IntTy.i32 0 ∧ ValAt out t 0 .null [] ∧ ∀ x, x ≠ t → out x = m x) ∨
  ∃ n, m n = none ∧ n < stackBlockBase ∧ SetPost out r b o t key es (.string bytes) [n]

theorem string_alloc_result (m : Mem) (size : Nat) :
    ∃ id out, allocStep m size = .ok (id, out) := by
  unfold allocStep
  cases readAllocMeta m with
  | none => exact ⟨_, _, rfl⟩
  | some q =>
    simp only
    split <;> exact ⟨_, _, rfl⟩

theorem json_set_string_n_correct
    (stack : StackPrefix m depth) (room : depth < 65536)
    (target : SetTarget m b o kb ko key es blk ptr ids)
    (source : StringSource m p sb so len src)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.ptr kb ko))
    (h2 : lc 2 = some p) (h3 : lc 3 = some (.int IntTy.u64 len)) :
    ∃ l out r, ExS Gen.prog ⟨lc,m,false⟩ Gen.tg3__json_set_string_n.body
      (.ret (some r)) ⟨l,out,false⟩ ∧
      StringSetPost m out r b o (stackSlot depth) key es ((src.drop so).take len) := by
  let t := stackSlot depth
  let z : Block := List.replicate 24 0
  let mz := m.upd t z
  let l := lc.upd 4 (.ptr t 0)
  let frame := frameLocals [0,1,2] [.ptr t 0,p,.int IntTy.u64 len]
  have push := stack.exec (lc := lc) (p := Gen.prog) (d := 4) (n := 24) room (by decide)
  have fresh : m t = none := stack.free _ (Nat.le_refl _) room
  have st : sb ≠ t := by
    intro e
    have h := source.block
    rw [e, fresh] at h
    contradiction
  have tm : t ≠ allocMetaBlockId := Nat.ne_of_lt (stackSlot_bounds room).2.2
  have hz : mz t = some z := by simp [mz]
  have space : 0+24 ≤ z.length := by simp [z]
  have addr : frame 1 = some (.ptr sb so) ∨
      (frame 1 = some .null ∧ sb = 4096 ∧ so = 5375 ∧ len = 0) := by
    change some p = _ ∨ (some p = _ ∧ _)
    simpa only [Option.some.injEq] using source.address
  have args : EvArgs Gen.prog ⟨l,mz,false⟩ [.var 4,.var 2,.var 3]
      [.ptr t 0,p,.int IntTy.u64 len] :=
    EvArgs.cons (EvE.var (by simp [l])) (EvArgs.cons (EvE.var (by simp [l,h2]))
      (EvArgs.cons (EvE.var (by simp [l,h3])) EvArgs.nil))
  let before := mz.upd t (splice (valInitBlock z 0) 0 (encodeLE 4 4))
  obtain ⟨id, mem, ha⟩ := string_alloc_result before (len+1)
  cases id with
  | none =>
    obtain ⟨out, body, hv, same⟩ := value_init_string_n_fail frame mz mem t 0 sb so len z
      rfl addr rfl hz space tm source.size ha
    have call := ExS.call_dst (d := 5) (f := 262) (fn := Gen.tg3json_value_init_string_n)
      args rfl rfl body
    refine ⟨_,out,.int IntTy.i32 0, ExS.seq push (ExS.seq call (ExS.seq_ret
      (ExS.ite (bc := true) (vc := boolVal true) (EvE.un (EvE.var
        (v := .int IntTy.i32 0) (by simp)) rfl) (truthy_boolVal true)
        (ExS.ret (EvE.const _))))), .inl ⟨rfl,hv,?_⟩⟩
    intro x hx
    exact (same x hx).trans (by simp [mz, t, hx])
  | some n =>
    have src' : mz sb = some src := by simp [mz, st, source.block]
    obtain ⟨_, body, hv⟩ := value_init_string_n_correct frame mz t 0 sb so z src len
      rfl addr rfl hz space src' source.space st tm source.notMeta source.size ha
    have call := ExS.call_dst (d := 5) (f := 262) (fn := Gen.tg3json_value_init_string_n)
      args rfl rfl body
    obtain ⟨empty, low, _⟩ := allocStep_success ha
    have nt : n ≠ t := by have : stackBlockBase ≤ t := (stackSlot_bounds room).1; omega
    have nm : n ≠ allocMetaBlockId := by unfold stackBlockBase at low; unfold allocMetaBlockId; omega
    have orig : m n = none := by simpa [before, mz, nt] using empty
    obtain ⟨nb, nr, ni⟩ := target.fresh orig
    obtain ⟨tb, tr, ti⟩ := target.fresh fresh
    have updated (bytes cell : Block) :
        SetTarget ((mem.upd n bytes).upd t cell) b o kb ko key es blk ptr ids := by
      apply target.frame
      intro x live xm
      have xt : x ≠ t := by intro e; simp [e,fresh] at live
      have xn : x ≠ n := by intro e; simp [e,orig] at live
      simp [xt, xn, allocStep_success_other ha xm xn, before, mz]
    obtain ⟨r,out,take,post,_⟩ := (updated _ _).take (i := 0)
      (lc := l.upd 5 (.int IntTy.i32 1)) (j := 4) (d := 5)
      (by simp [l,h0]) (by simp [l,h1]) (by simp [l]) tb tm tr ti hv (by simp)
      (by simp only [List.mem_singleton]; rintro x rfl; exact ⟨nb,nt,nm,nr,ni⟩)
    exact ⟨_,out,r,ExS.seq push (ExS.seq call (ExS.seq
      (ExS.ite (bc := false) (vc := boolVal false) (EvE.un (EvE.var
        (v := .int IntTy.i32 1) (by simp)) rfl) (truthy_boolVal false) ExS.skip)
      (ExS.seq take (ExS.ret (EvE.var (by simp)))))), .inr ⟨n,orig,low,post⟩⟩

theorem json_set_string_n_call {args : List Expr} {d : Nat}
    (stack : StackPrefix m depth) (room : depth < 65536)
    (target : SetTarget m b o kb ko key es blk ptr ids)
    (source : StringSource m p sb so len src)
    (argsOk : EvArgs Gen.prog ⟨lc,m,false⟩ args [.ptr b o,.ptr kb ko,p,.int IntTy.u64 len]) :
    ∃ out r, ExS Gen.prog ⟨lc,m,false⟩ (.callS (some d) 303 args) .normal
        ⟨lc.upd d r, restoreStack m out, false⟩ ∧
      StringSetPost m out r b o (stackSlot depth) key es ((src.drop so).take len) := by
  obtain ⟨_,out,r,body,post⟩ := json_set_string_n_correct
    (lc := frameLocals [0,1,2,3] [.ptr b o,.ptr kb ko,p,.int IntTy.u64 len])
    stack room target source rfl rfl rfl rfl
  exact ⟨out,r,ExS.callS_dst (fn := Gen.tg3__json_set_string_n) argsOk rfl rfl body,post⟩

theorem json_set_string_correct
    (stack : StackPrefix m depth) (room : depth < 65536)
    (target : SetTarget m b o kb ko key es blk ptr ids)
    (source : StringSource m p sb so len src)
    (nul : p ≠ .null → strlenFrom src so = some (so+len))
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.ptr kb ko)) (h2 : lc 2 = some p) :
    ∃ l out r, ExS Gen.prog ⟨lc,m,false⟩ Gen.tg3__json_set_string.body
      (.ret (some r)) ⟨l,restoreStack m out,false⟩ ∧
      StringSetPost m out r b o (stackSlot depth) key es ((src.drop so).take len) := by
  let l := lc.upd 3 (.int IntTy.u64 0)
  let l' := lc.upd 3 (.int IntTy.u64 len)
  have zero : ExS Gen.prog ⟨lc,m,false⟩
      (.set 3 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal ⟨l,m,false⟩ :=
    ExS.set (EvE.cast (EvE.const _) rfl)
  have test : ExS Gen.prog ⟨l,m,false⟩
      (.ite (.var 2) (.set 3 (.strlen (.var 2))) .skip) .normal ⟨l',m,false⟩ := by
    have hp : l 2 = some p := by simp [l,h2]
    rcases source.address with e | ⟨e,_,_,hl⟩
    · subst p
      have he : strlenAt m (.ptr sb so) = .ok (.int IntTy.u64 len) := by
        simp [strlenAt, source.block, nul (by simp)]
      have step := ExS.set (p := Gen.prog) (i := 3) (EvE.strlen (s := ⟨l,m,false⟩) (EvE.var (i := 2) hp) he)
      apply ExS.ite (bc := true) (EvE.var hp) rfl
      simpa [l,l'] using step
    · subst p
      subst len
      exact ExS.ite (bc := false) (EvE.var hp) rfl ExS.skip
  obtain ⟨out,r,call,post⟩ := json_set_string_n_call (lc := l') (d := 4)
    (args := [.var 0,.var 1,.var 2,.var 3]) stack room target source
    (EvArgs.cons (EvE.var (by simp [l',h0])) (EvArgs.cons (EvE.var (by simp [l',h1]))
      (EvArgs.cons (EvE.var (by simp [l',h2])) (EvArgs.cons (EvE.var (by simp [l'])) EvArgs.nil))))
  exact ⟨_,out,r,ExS.seq zero (ExS.seq test (ExS.seq call
    (ExS.ret (EvE.var (by simp))))),post⟩

theorem json_set_string_call {args : List Expr} {d : Nat}
    (stack : StackPrefix m depth) (room : depth < 65536)
    (target : SetTarget m b o kb ko key es blk ptr ids)
    (source : StringSource m p sb so len src)
    (nul : p ≠ .null → strlenFrom src so = some (so+len))
    (argsOk : EvArgs Gen.prog ⟨lc,m,false⟩ args [.ptr b o,.ptr kb ko,p]) :
    ∃ out r, ExS Gen.prog ⟨lc,m,false⟩ (.callS (some d) 304 args) .normal
        ⟨lc.upd d r, restoreStack m out, false⟩ ∧
      StringSetPost m out r b o (stackSlot depth) key es ((src.drop so).take len) := by
  obtain ⟨_,out,r,body,post⟩ := json_set_string_correct
    (lc := frameLocals [0,1,2] [.ptr b o,.ptr kb ko,p])
    stack room target source nul rfl rfl rfl
  have call := ExS.callS_dst (d := d) (f := 304) (fn := Gen.tg3__json_set_string)
    argsOk rfl rfl body
  have twice : restoreStack m (restoreStack m out) = restoreStack m out := by
    funext x
    unfold restoreStack
    cases m x <;> split <;> rfl
  change ExS _ _ _ _ ⟨_, restoreStack m (restoreStack m out), false⟩ at call
  rw [twice] at call
  exact ⟨out,r,call,post⟩

end GlTF.C.Proofs
