import GlTF.C.Proofs.ErrPool
import GlTF.C.WriteOptions

/-! Writer options initialization (329), before a writer arena exists. -/
namespace GlTF.C.Proofs.WriterOptions
open GlTF GlTF.C
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

variable {m : Mem} {q o : Nat} {lc : Locals} {args : List Expr}

private theorem null_body (m : Mem) :
    ExS Gen.prog ⟨frameLocals [0] [.null],m,false⟩ Gen.tg3_write_options_init.body
      (.ret none) ⟨frameLocals [0] [.null],m,false⟩ :=
  ExS.seq_ret (ExS.ite (bc := true) (evLnotNull (EvE.var rfl)) rfl ExS.ret_none)

/-- Initialization accepts a null pointer and preserves all memory. -/
theorem call_null (ha : EvArgs Gen.prog ⟨lc,m,false⟩ args [.null]) :
    ExS Gen.prog ⟨lc,m,false⟩ (.call none 329 args) .normal ⟨lc,m,false⟩ :=
  ExS.call (fn := Gen.tg3_write_options_init) ha rfl rfl (null_body m) (.inr rfl)

/-- C clears the entire structure and then sets pretty_print, memory_budget
    and arena_block_size. The untouched spans include callbacks and padding. -/
theorem body (room : Room m q (o + 160)) :
    ∃ out, ExS Gen.prog ⟨frameLocals [0] [.ptr q o],m,false⟩ Gen.tg3_write_options_init.body
      .normal ⟨frameLocals [0] [.ptr q o],out,false⟩ ∧
      Wr q o 160 m out ∧ At out q o (WriteOptions.bytes {}) := by
  let l := frameLocals [0] [.ptr q o]
  have p : ∀ n, EvE Gen.prog ⟨l,n,false⟩ (.var 0) (.ptr q o) := fun _ => EvE.var rfl
  obtain ⟨m1,x1,w1,z⟩ := zero_raw (lc := l) (args := [.var 0,.const (.int IntTy.u64 160)])
    room (by decide) (EvArgs.cons (p _) (EvArgs.cons (EvE.const _) EvArgs.nil))
  have h1 := w1.has room
  obtain ⟨m2,x2,w2,a2⟩ := raw_i32 (d := o + 0) (h1.le (by omega))
    (raw_field (p _) (h1.le (by omega))) (EvE.const (.int IntTy.i32 1))
  have h2 := w2.has h1
  obtain ⟨m3,x3,w3,a3⟩ := raw_u64 (d := o + 104 + 0) (h2.le (by omega))
    (raw_field (raw_field (p _) (h2.le (by omega))) (h2.le (by omega)))
    (EvE.cast (EvE.bin (EvE.const (.int IntTy.u64 1)) (EvE.const (.int IntTy.i32 30))
      (show evalBin .shl (some IntTy.u64) _ _ = .ok (.int IntTy.u64 1073741824) from rfl))
      (show evalCast IntTy.u64 _ = .ok (.int IntTy.u64 1073741824) from rfl))
  have h3 := w3.has h2
  obtain ⟨m4,x4,w4,a4⟩ := raw_u32 (d := o + 104 + 16) (h3.le (by omega))
    (raw_field (raw_field (p _) (h3.le (by omega))) (h3.le (by omega)))
    (EvE.bin (EvE.const (.int IntTy.u32 256)) (EvE.const (.int IntTy.u32 1024))
      (show evalBin .mul (some IntTy.u32) _ _ = .ok (.int IntTy.u32 262144) from rfl))
  refine ⟨m4,ExS.seq (ExS.ite (bc := false) (evLnotPtr (p _)) rfl ExS.skip)
    (ExS.seq x1 (ExS.seq x2 (ExS.seq x3 x4))),
    w1.trans ((w2.mono (by omega) (by omega)).trans
      ((w3.mono (by omega) (by omega)).trans (w4.mono (by omega) (by omega)))),?_⟩
  have zeros : ∀ i k, 4 ≤ i → i+k ≤ 160 → (i+k ≤ 104 ∨ 112 ≤ i) →
      (i+k ≤ 120 ∨ 124 ≤ i) → At m4 q (o+i) (encodeLE k 0) := by
    intro i k lo hi gap1 gap2
    exact ((((z.sub (o' := o+i) (l' := k) (by omega) (by omega)).wr w2 (by omega)).wr
      w3 (by omega)).wr w4 (by omega)).at (Nat.le_refl _) (Nat.le_refl _)
  have pretty := w4.at (w3.at a2 (by simp)) (by simp)
  have budget := w4.at a3 (by simp)
  have flags := pretty.app (zeros 4 100 (by decide) (by decide) (by decide) (by decide))
  have mem := (flags.app budget).app (zeros 112 8 (by decide) (by decide) (by decide) (by decide))
  exact (mem.app a4).app (zeros 124 36 (by decide) (by decide) (by decide) (by decide))

theorem call (room : Room m q (o + 160)) (ha : EvArgs Gen.prog ⟨lc,m,false⟩ args [.ptr q o]) :
    ∃ out, ExS Gen.prog ⟨lc,m,false⟩ (.call none 329 args) .normal ⟨lc,out,false⟩ ∧
      Wr q o 160 m out ∧ At out q o (WriteOptions.bytes {}) := by
  obtain ⟨out,run,frame,data⟩ := body room
  exact ⟨out,ExS.call (fn := Gen.tg3_write_options_init) ha rfl rfl run (.inl rfl),frame,data⟩

/-- Top-level execution also covers the early return for NULL. -/
theorem callFunc_null (m : Mem) :
    ∃ K, ∀ n, K ≤ n → callFunc Gen.prog n 329 [.null] m = .ok (none,m) :=
  callFunc_of_ExS (fn := Gen.tg3_write_options_init) rfl rfl (null_body m)

theorem callFunc_init (room : Room m q (o + 160)) :
    ∃ out K, (∀ n, K ≤ n → callFunc Gen.prog n 329 [.ptr q o] m = .ok (none,out)) ∧
      Wr q o 160 m out ∧ At out q o (WriteOptions.bytes {}) := by
  obtain ⟨out,⟨K,run⟩,frame,data⟩ := body room
  refine ⟨out,K,fun n hn => ?_,frame,data⟩
  have fn : Gen.prog 329 = some Gen.tg3_write_options_init := rfl
  have len : Gen.tg3_write_options_init.params.length = [Val.ptr q o].length := rfl
  simp only [callFunc,fn,len,ite_true]
  rw [show Gen.tg3_write_options_init.params = [0] by rfl,run n hn]

end GlTF.C.Proofs.WriterOptions
