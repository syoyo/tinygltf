/-
  The error stack, public side: formatted messages
  (`tg3__error_record_text`), `tg3_error_stack_init`, `tg3_error_stack_free`
  and the queries. What is not covered is `tg3__format_error` itself: the theorem about
  formatted messages holds for every buffer content and every return value.
-/
import GlTF.C.Proofs.ErrOps

namespace GlTF.C.Proofs.ErrStack
open GlTF GlTF.C GlTF.Json GlTF.FromJson GlTF.C.Proofs
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {m m' m1 m2 : Mem} {q d n k v b o : Nat} {lc : Locals} {args : List Expr}

/-! ### Formatted messages -/

/-- Bytes kept of a formatted message: `n` is what `tg3__format_error` returned (as an
    `int`, so 2^31 and up are negative), `size` is the buffer size. -/
def textLen (size n : Nat) : Nat := min (if n < 2147483648 then n else 0) (size - 1)

theorem gtZeroI32 {x : Expr} (h : EvE Gen.prog ⟨lc, m, false⟩ x (.int IntTy.i32 n)) (hn : n < 4294967296) :
    EvE Gen.prog ⟨lc, m, false⟩ (.bin .gt (some IntTy.i32) x (.const (.int IntTy.i32 0))) (boolVal (decide (0 < n ∧ n < 2147483648))) := by
  refine EvE.bin h (EvE.const _) ?_
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, boolVal, IntTy.toInt, IntTy.i32, IntTy.modulus]
  (repeat' split) <;> omega

/-- `tg3__error_record_text`: the first `textLen` bytes of the buffer become a
    NUL-terminated message in the pool, or the fixed text is used when there is
    no memory for it; then the entry is recorded. -/
theorem record_text_ok {S : ES} {s so sev code size : Nat} {path : Val} {cs : Bytes} (H : StackAt m q d S)
    (hb : At m s so cs) (hlen : cs.length = size) (hsz : 0 < size) (hsz2 : size < 4294967272) (hn : n < 4294967296) (hd : d + 32 < 4294967296)
    (hsq : s ≠ q) (hsi : s ∉ S.ids) (hsm : s ≠ allocMetaBlockId) (hs : sev < 4294967296) (hc : code < 4294967296)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr q d, .int IntTy.u32 sev, .int IntTy.u32 code, path, .ptr s so, .int IntTy.u64 size, .int IntTy.i32 n]) :
    ∃ m' S' m1 S1 msg, ExS Gen.prog ⟨lc, m, false⟩ (.call none 220 args) .normal ⟨lc, m', false⟩ ∧ StackAt m' q d S' ∧ Mv q d m S m' S' ∧
      S1.log = S.log ∧ S1.cap = S.cap ∧ S1.err = S.err ∧ S1.errs = S.errs ∧
      Rec m1 S1 ⟨sev, code, msg, path, 18446744073709551615⟩ S' ∧
      ((∃ b o, msg = .ptr b o ∧ InPool S'.msgs b o (cs.take (textLen size n) ++ [0]).length ∧ At m' b o (cs.take (textLen size n) ++ [0])) ∨
       (msg = .ptr 4096 6794 ∧ allocStep m (24 + newCap (textLen size n)) = .ok (none, m))) := by
  let fl := frameLocals [0, 1, 2, 3, 4, 5, 6] [.ptr q d, .int IntTy.u32 sev, .int IntTy.u32 code, path, .ptr s so, .int IntTy.u64 size, .int IntTy.i32 n]
  let L := textLen size n
  let k := if n < 2147483648 then n else 0
  have hL : L < size := by simp only [L, textLen]; omega
  let l0 := fl.upd 7 (.int IntTy.u64 0)
  let l1 := fl.upd 7 (.int IntTy.u64 k)
  let l2 := fl.upd 7 (.int IntTy.u64 L)
  have x0 : ExS Gen.prog ⟨fl, m, false⟩ (.set 7 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) .normal ⟨l0, m, false⟩ := ExS.set (EvE.cast (EvE.const _) rfl)
  have x1 : ExS Gen.prog ⟨l0, m, false⟩ (.ite (.un .lnot ⟨32, true⟩ (.var 0)) (.ret none) .skip) .normal ⟨l0, m, false⟩ :=
    ExS.ite (bc := false) (evLnotPtr (EvE.var (i := 0) rfl)) (truthy_boolVal false) ExS.skip
  have x2 : ExS Gen.prog ⟨l0, m, false⟩ (.ite (.bin .gt (some ⟨32, true⟩) (.var 6) (.const (.int ⟨32, true⟩ 0))) (.set 7 (.cast ⟨64, false⟩ (.var 6))) .skip) .normal ⟨l1, m, false⟩ := by
    refine iteD (gtZeroI32 (EvE.var (i := 6) rfl) hn) (fun h => ?_) (fun h => ?_)
    · have e : l1 = l0.upd 7 (.int IntTy.u64 n) := by simp only [l1, l0, k, if_pos h.2, Locals.upd_upd_same]
      rw [e]
      refine ExS.set (EvE.cast (EvE.var (i := 6) (v := .int IntTy.i32 n) rfl) ?_)
      have h1 : IntTy.toInt IntTy.i32 n = (n : Int) := by simp [IntTy.toInt, IntTy.i32, IntTy.modulus]; omega
      have h2 : ((n : Int) % ((IntTy.u64.modulus : Nat) : Int)).toNat = n := by
        rw [show IntTy.u64.modulus = 18446744073709551616 by rfl]; omega
      show Res.ok (Val.int IntTy.u64 (IntTy.u64.wrap (IntTy.i32.toInt n))) = _
      rw [h1]; simp only [IntTy.wrap, h2]
    · have e : l1 = l0 := by
        have : k = 0 := by simp only [k]; split <;> omega
        simp only [l1, l0, this]
      rw [e]; exact ExS.skip
  have x3 : ExS Gen.prog ⟨l1, m, false⟩ (.ite (.bin .ge (some ⟨64, false⟩) (.var 7) (.var 5)) (.set 7 (.bin .sub (some ⟨64, false⟩) (.var 5) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))) .skip) .normal ⟨l2, m, false⟩ := by
    refine iteD (geU64 (EvE.var (i := 7) (v := .int IntTy.u64 k) rfl) (EvE.var (i := 5) (v := .int IntTy.u64 size) rfl)) (fun h => ?_) (fun h => ?_)
    · have e : l2 = l1.upd 7 (.int IntTy.u64 (size - 1)) := by
        have : L = size - 1 := by simp only [L, textLen]; simp only [k] at h; omega
        simp only [l2, l1, this, Locals.upd_upd_same]
      rw [e]
      exact ExS.set (evSubU64Le l1 m false size 1 _ _ (EvE.var (i := 5) rfl) (EvE.cast (EvE.const (.int IntTy.u32 1)) rfl) (by omega))
    · have e : l2 = l1 := by
        have : L = k := by simp only [L, textLen]; simp only [k] at h ⊢; omega
        simp only [l2, l1, this]
      rw [e]; exact ExS.skip
  have hcs : At m s so (cs.take L) := by
    have : At m s so (cs.take L ++ cs.drop L) := by rw [List.take_append_drop]; exact hb
    exact this.left
  have hcl : (cs.take L).length = L := by rw [List.length_take]; omega
  obtain ⟨v, m1, x4, hr⟩ := store_msg_ok (lc := l2) (i := 8) (args := [.var 0, .var 4, .var 7]) H hcs hsq hsi hsm (by omega) hd
    (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) (EvArgs.cons (by rw [hcl]; exact EvE.var rfl) EvArgs.nil)))
  have fin : ∀ (S1 : ES) (msg : Val), StackAt m1 q d S1 →
      ExS Gen.prog ⟨l2.upd 8 v, m1, false⟩ (.ite (.un .lnot ⟨32, true⟩ (.var 8)) (.set 8 (.const (.ptr 4096 6794))) .skip) .normal ⟨(l2.upd 8 v).upd 8 msg, m1, false⟩ →
      ∃ m' S', ExS Gen.prog ⟨lc, m, false⟩ (.call none 220 args) .normal ⟨lc, m', false⟩ ∧ StackAt m' q d S' ∧ Mv q d m1 S1 m' S' ∧ Rec m1 S1 ⟨sev, code, msg, path, 18446744073709551615⟩ S' := by
    intro S1 msg H1 x5
    obtain ⟨m', S', x6, H2, M2, R⟩ := record_ok (lc := (l2.upd 8 v).upd 8 msg) (args := [.var 0, .var 1, .var 2, .var 8, .var 3, .cast ⟨64, true⟩ (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1)))])
      ⟨sev, code, msg, path, 18446744073709551615⟩ H1 hs hc
      (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl)
        (EvArgs.cons (EvE.cast (EvE.un (EvE.const _) rfl) rfl) EvArgs.nil))))))
    exact ⟨m', S', ExS.call (fn := Gen.tg3__error_record_text) ha rfl rfl (ExS.seq x0 (ExS.seq x1 (ExS.seq x2 (ExS.seq x3 (ExS.seq x4 (ExS.seq x5 x6)))))) (Or.inl rfl), H2, M2, R⟩
  rcases hr with ⟨rfl, rfl, hal⟩ | ⟨b, o, l, rfl, H1, M1, hp, ht⟩
  · obtain ⟨m', S', x, H2, M2, R⟩ := fin S (.ptr 4096 6794) H (ExS.ite (bc := true) (evLnotNull (EvE.var rfl)) (truthy_boolVal true) (ExS.set (EvE.const _)))
    rw [hcl] at hal
    exact ⟨m', S', m1, S, _, x, H2, M2, rfl, rfl, rfl, rfl, R, Or.inr ⟨rfl, hal⟩⟩
  · obtain ⟨m', S', x, H2, M2, R⟩ := fin _ (.ptr b o) H1 (by
      rw [Locals.upd_upd_same]; exact ExS.ite (bc := false) (evLnotPtr (EvE.var rfl)) (truthy_boolVal false) ExS.skip)
    exact ⟨m', S', m1, { S with msgs := l }, _, x, H2, M1.trans M2 H1.qn H2.qn H1.im H2.im H.qn H.im, rfl, rfl, rfl, rfl, R, Or.inl ⟨b, o, rfl, M2.keep hp ht⟩⟩

theorem record_text_null {vs : List Val} (hl : vs.length = 6) (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args (.null :: vs)) :
    ExS Gen.prog ⟨lc, m, false⟩ (.call none 220 args) .normal ⟨lc, m, false⟩ :=
  ExS.call (fn := Gen.tg3__error_record_text) ha rfl (by simp [hl, Gen.tg3__error_record_text])
    (ExS.seq (ExS.set (EvE.cast (EvE.const _) rfl)) (ExS.seq_ret (ExS.ite (bc := true) (evLnotNull (EvE.var (i := 0) (by rfl))) (truthy_boolVal true) ExS.ret_none))) (Or.inr rfl)

/-! ### `tg3_error_stack_init` and `tg3_error_stack_free` -/

theorem empty_at (hz : World.Zs q d 32 m) (hq : q ≠ allocMetaBlockId) (hI : AllocInv m) : StackAt m q d .empty := by
  have z8 : ∀ {a}, a + 8 ≤ 32 → At m q (d + a) (encodeLE 8 0) := fun h => hz.at (by omega) (by omega)
  have z4 : ∀ {a}, a + 4 ≤ 32 → At m q (d + a) (encodeLE 4 0) := fun {a} h => by
    obtain ⟨blk, h1, h2, h3⟩ := hz
    refine ⟨blk, h1, by rw [encodeLE_length]; omega, ?_⟩
    rw [encodeLE_length, World.encodeLE_zero]
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take, List.getElem?_drop, List.getElem?_replicate]
    split
    · exact h3 _ (by omega) (by omega)
    · rfl
  exact ⟨⟨z8 (a := 0) (by omega), z4 (by omega), z4 (by omega), z4 (by omega), z4 (by omega), z8 (by omega)⟩, by decide, by decide, by decide, by decide,
    fun h => absurd rfl h, trivial, by simp [ES.ids, ES.eids, ES.empty], hq, by simp [ES.ids, ES.eids, ES.empty], hI⟩

theorem init_ok (hh : Room m q (d + 32)) (hq : q ≠ allocMetaBlockId) (hI : AllocInv m) (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr q d]) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none 221 args) .normal ⟨lc, m', false⟩ ∧ Wr q d 32 m m' ∧ StackAt m' q d .empty := by
  let fl := frameLocals [0] [.ptr q d]
  obtain ⟨m1, x, w, z⟩ := zero_raw (lc := fl) (args := [.var 0, .const (.int IntTy.u64 32)]) hh (by omega) (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.const _) EvArgs.nil))
  exact ⟨m1, ExS.call (fn := Gen.tg3_error_stack_init) ha rfl rfl (ExS.seq (ExS.ite (bc := false) (evLnotPtr (EvE.var rfl)) (truthy_boolVal false) ExS.skip) x) (Or.inl rfl),
    w, empty_at z hq (w.inv hq hI)⟩

/-- The loop of `tg3_error_stack_free` releases every pool block once. -/
theorem free_loop : ∀ (l : List Msg) (lc : Locals) (m : Mem), Chain m l → (l.map Msg.b).Nodup → allocMetaBlockId ∉ l.map Msg.b → AllocInv m → lc 1 = some (hdp l) →
    ∃ lc' m', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3_error_stack_free_loop0 .normal ⟨lc', m', false⟩ ∧ lc' 0 = lc 0 ∧ AllocInv m' ∧
      (∀ x ∈ l.map Msg.b, m' x = none) ∧ ∀ x, x ∉ l.map Msg.b → m' x = m x := by
  intro l
  induction l with
  | nil =>
    intro lc m _ _ _ hI h1
    exact ⟨lc, m, ExS.loop_brk (ExS.ite (bc := false) (EvE.var h1) rfl ExS.brk), rfl, hI, fun x h => by simp at h, fun _ _ => rfl⟩
  | cons y l ih =>
    intro lc m hc hnd him hI h1
    obtain ⟨hb, hc⟩ := hc
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.mem_cons, not_or] at him
    obtain ⟨blk, g1, g2⟩ := hb.blk
    have v1 : EvE Gen.prog ⟨lc, m, false⟩ (.var 1) (.ptr y.b 0) := EvE.var h1
    have hf : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 1) 0) (.ptr y.b 0) := raw_field v1 ⟨blk, g1, by omega⟩
    have x1 : ExS Gen.prog ⟨lc, m, false⟩ (.set 2 (.load .ptr (.field (.var 1) 0))) .normal ⟨lc.upd 2 (hdp l), m, false⟩ := by
      refine ExS.set ?_
      have h0 := hb.next
      cases l with
      | nil => exact ld_null hf h0
      | cons z l => exact ld_ptr hf h0 hc.1.id32 (by omega)
    have x2 : ExS Gen.prog ⟨lc.upd 2 (hdp l), m, false⟩ (.freeAny (.var 1)) .normal ⟨lc.upd 2 (hdp l), m.erase y.b, false⟩ :=
      ExS.freeAny (EvE.var (by simpa [Locals.upd, hdp] using h1)) rfl (Ne.symm him.1) g1
    have x3 : ExS Gen.prog ⟨lc.upd 2 (hdp l), m.erase y.b, false⟩ (.set 1 (.var 2)) .normal ⟨(lc.upd 2 (hdp l)).upd 1 (hdp l), m.erase y.b, false⟩ := ExS.set (EvE.var rfl)
    have er : ∀ x, x ≠ y.b → (m.erase y.b) x = m x := fun x h => by simp [Mem.erase, h]
    obtain ⟨lc', m', x, h0, I, k1, k2⟩ := ih ((lc.upd 2 (hdp l)).upd 1 (hdp l)) (m.erase y.b)
      (hc.eqm fun x hx => er _ fun e => hnd.1 (e ▸ List.mem_map_of_mem hx)) hnd.2 him.2 (vfree_AllocInv_erase hI (Ne.symm him.1)) rfl
    refine ⟨lc', m', ExS.loop_next (ExS.ite (bc := true) v1 rfl (ExS.seq x1 (ExS.seq x2 x3))) (Or.inl rfl) ExS.skip x, h0, I, fun z hz => ?_, fun z hz => ?_⟩
    · rcases List.mem_cons.1 hz with rfl | hz
      · rw [k2 _ hnd.1]; simp [Mem.erase]
      · exact k1 z hz
    · rw [List.map_cons, List.mem_cons, not_or] at hz
      rw [k2 z hz.2, er z hz.1]

/-- `tg3_error_stack_free`: every block the stack owned is released exactly
    once, nothing else changes, and the stack is empty and usable again. -/
theorem free_ok {S : ES} (H : StackAt m q d S) (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr q d]) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none 222 args) .normal ⟨lc, m', false⟩ ∧ StackAt m' q d .empty ∧
      (∀ x ∈ S.ids, m' x = none) ∧ (∀ x, x ≠ q → x ∉ S.ids → m' x = m x) ∧
      ∀ o bs, o + bs.length ≤ d ∨ d + 32 ≤ o → At m q o bs → At m' q o bs := by
  let fl := frameLocals [0] [.ptr q d]
  have hr := H.hd.room
  have hnd := List.nodup_append.1 (List.nodup_cons.1 H.nd).2
  have hqe : q ∉ S.eids := fun h => H.qn (List.mem_append.2 (Or.inl h))
  have hqm : q ∉ S.msgs.map Msg.b := fun h => H.qn (List.mem_append.2 (Or.inr h))
  let l1 := fl.upd 1 (hdp S.msgs)
  have x1 : ExS Gen.prog ⟨fl, m, false⟩ (.set 1 (.load .ptr (.field (.var 0) 24))) .normal ⟨l1, m, false⟩ := by
    refine ExS.set ?_
    have h24 := H.hd.h24
    have hc := H.chain
    have hf := raw_field (e := .var 0) (lc := fl) (a := 24) (EvE.var (i := 0) rfl) (hr.le (by omega))
    cases hm : S.msgs with
    | nil => rw [hm] at h24; exact ld_null hf h24
    | cons x xs => rw [hm] at h24 hc; exact ld_ptr hf h24 hc.1.id32 (by omega)
  obtain ⟨l2, m2, x2, h0, I2, k1, k2⟩ := free_loop S.msgs l1 m H.chain hnd.2.1 (fun h => H.im (List.mem_append.2 (Or.inr h))) H.inv rfl
  have h0 : l2 0 = some (.ptr q d) := h0
  have q2 := k2 q hqm
  obtain ⟨m3, x3, I3, k3, z3⟩ : ∃ m3, ExS Gen.prog ⟨l2, m2, false⟩ (.freeAny (.load .ptr (.field (.var 0) 0))) .normal ⟨l2, m3, false⟩ ∧ AllocInv m3 ∧
      (∀ x, x ∉ S.eids → m3 x = m2 x) ∧ ∀ x ∈ S.eids, m3 x = none := by
    have g0 := H.hd.h0
    have hf := raw_field (m := m2) (a := 0) (EvE.var (p := Gen.prog) (s := ⟨l2, m2, false⟩) (i := 0) h0) ((H.hd.eqm q2).room.le (by omega))
    by_cases hen : S.cap = 0
    · rw [ES.entp, if_pos hen] at g0
      exact ⟨m2, ExS.freeAny_null (ld_null hf (g0.eqm q2)) rfl, I2, fun _ _ => rfl, fun x h => by simp [ES.eids, hen] at h⟩
    · have hE := H.ent hen
      have hee : S.ent ∈ S.eids := by simp [ES.eids, hen]
      have hem : S.ent ≠ allocMetaBlockId := fun e => H.im (e ▸ List.mem_append.2 (Or.inl hee))
      obtain ⟨blk, g, _⟩ := hE.blk
      rw [ES.entp, if_neg hen] at g0
      exact ⟨m2.erase S.ent, ExS.freeAny (ld_ptr hf (g0.eqm q2) hE.id32 (by omega)) rfl hem ((k2 _ fun h => hnd.2.2 _ hee _ h rfl).trans g),
        vfree_AllocInv_erase I2 hem, fun x h => by simp [ES.eids, hen] at h; simp [Mem.erase, h], fun x h => by simp [ES.eids, hen] at h; simp [Mem.erase, h]⟩
  have q3 := (k3 q hqe).trans q2
  obtain ⟨m4, x4, w4, z4⟩ := zero_raw (lc := l2) (args := [.var 0, .const (.int IntTy.u64 32)]) (H.hd.eqm q3).room (by omega)
    (EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.const _) EvArgs.nil))
  refine ⟨m4, ExS.call (fn := Gen.tg3_error_stack_free) ha rfl rfl (ExS.seq (ExS.ite (bc := false) (evLnotPtr (EvE.var rfl)) (truthy_boolVal false) ExS.skip)
      (ExS.seq x1 (ExS.seq x2 (ExS.seq x3 x4)))) (Or.inl rfl), empty_at z4 H.qm (w4.inv H.qm I3), fun x h => ?_, fun x h1 h2 => ?_, fun o l h1 h2 => w4.at (h2.eqm q3) (by omega)⟩
  · rw [w4.other x fun e => H.qn (e ▸ h)]
    by_cases g : x ∈ S.eids
    · exact z3 x g
    · rw [k3 x g]; exact k1 x ((List.mem_append.1 h).resolve_left g)
  · rw [w4.other x h1, k3 x fun g => h2 (List.mem_append.2 (Or.inl g)), k2 x fun g => h2 (List.mem_append.2 (Or.inr g))]

/-- No leaks: after any operations on an empty stack (composed by `Mv.trans`)
    and `tg3_error_stack_free`, all memory outside the 32-byte struct and the
    allocator's own state is what it was before. -/
theorem no_leak {m0 : Mem} {S : ES} (M : Mv q d m0 .empty m S) (H : StackAt m q d S) (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr q d]) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none 222 args) .normal ⟨lc, m', false⟩ ∧ StackAt m' q d .empty ∧
      (∀ x, x ≠ q → x ≠ allocMetaBlockId → m' x = m0 x) ∧ ∀ o bs, o + bs.length ≤ d ∨ d + 32 ≤ o → At m0 q o bs → At m' q o bs := by
  obtain ⟨m', x, H', k1, k2, k3⟩ := free_ok H ha
  have e : ∀ x, x ∉ ES.empty.ids := fun x h => by simp [ES.ids, ES.eids, ES.empty] at h
  refine ⟨m', x, H', fun y h1 h2 => ?_, fun o bs h g => k3 o bs h (M.rest o bs h g)⟩
  by_cases h : y ∈ S.ids
  · rw [k1 y h, M.fresh y h (e y)]
  · rw [k2 y h1 h, M.other y h1 h2 (e y) h]

theorem init_null (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.null]) : ExS Gen.prog ⟨lc, m, false⟩ (.call none 221 args) .normal ⟨lc, m, false⟩ :=
  ExS.call (fn := Gen.tg3_error_stack_init) ha rfl rfl (ExS.seq_ret (ExS.ite (bc := true) (evLnotNull (EvE.var (i := 0) rfl)) (truthy_boolVal true) ExS.ret_none)) (Or.inr rfl)

theorem free_null (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.null]) : ExS Gen.prog ⟨lc, m, false⟩ (.call none 222 args) .normal ⟨lc, m, false⟩ :=
  ExS.call (fn := Gen.tg3_error_stack_free) ha rfl rfl (ExS.seq_ret (ExS.ite (bc := true) (evLnotNull (EvE.var (i := 0) rfl)) (truthy_boolVal true) ExS.ret_none)) (Or.inr rfl)

/-! ### Queries -/

theorem has_error_ok {S : ES} {i : Nat} (H : StackAt m q d S) (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr q d]) :
    ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 223 args) .normal ⟨lc.upd i (.int IntTy.i32 S.err), m, false⟩ :=
  ExS.call_dst (fn := Gen.tg3_errors_has_error) ha rfl rfl (ExS.ret (EvE.cond (bc := true) (EvE.var (i := 0) (v := .ptr q d) rfl) rfl
    (ld_int IntTy.i32 rfl (raw_field (EvE.var rfl) (H.hd.room.le (by omega))) H.hd.h16 H.err32)))

theorem count_ok {S : ES} {i : Nat} (H : StackAt m q d S) (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr q d]) :
    ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 224 args) .normal ⟨lc.upd i (.int IntTy.u32 S.log.length), m, false⟩ :=
  ExS.call_dst (fn := Gen.tg3_errors_count) ha rfl rfl (ExS.ret (EvE.cond (bc := true) (EvE.var (i := 0) (v := .ptr q d) rfl) rfl
    (ld_int IntTy.u32 rfl (raw_field (EvE.var rfl) (H.hd.room.le (by omega))) H.hd.h8 (by have := H.le; have := H.cap32; omega))))

/-- `tg3_errors_get`: null for an index out of range, otherwise a pointer to
    the entry with that index. -/
theorem get_ok {S : ES} {i idx : Nat} (H : StackAt m q d S) (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr q d, .int IntTy.u32 idx]) :
    ∃ r, ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 225 args) .normal ⟨lc.upd i r, m, false⟩ ∧
      ((S.log.length ≤ idx ∧ r = .null) ∨ ∃ x, S.log[idx]? = some x ∧ r = .ptr S.ent (idx * 32) ∧ At m S.ent (idx * 32) x.enc) := by
  let fl := frameLocals [0, 1] [.ptr q d, .int IntTy.u32 idx]
  have hr := H.hd.room
  have hle := H.le
  have hc := H.cap32
  have c := geU32 (EvE.var (p := Gen.prog) (s := ⟨fl, m, false⟩) (i := 1) rfl)
    (ld_int IntTy.u32 rfl (raw_field (e := .var 0) (lc := fl) (a := 8) (EvE.var (i := 0) rfl) (hr.le (by omega))) H.hd.h8 (by omega))
  have c' := EvE.lor_false (evLnotPtr (EvE.var (p := Gen.prog) (s := ⟨fl, m, false⟩) (i := 0) rfl)) (truthy_boolVal false) c (truthy_boolVal _)
  by_cases h : idx ≥ S.log.length
  · exact ⟨.null, ExS.call_dst (fn := Gen.tg3_errors_get) ha rfl rfl (ExS.seq_ret (iteD c' (fun _ => ExS.ret (EvE.const _)) (fun g => absurd h g))), Or.inl ⟨h, rfl⟩⟩
  · have hen : S.cap ≠ 0 := by omega
    have hE := H.ent hen
    have h0 := H.hd.h0
    rw [ES.entp, if_neg hen] at h0
    have hl := hE.log
    have hs : S.log = S.log.take idx ++ (S.log[idx] :: S.log.drop (idx + 1)) := (List.take_append_drop idx S.log).symm.trans (by rw [List.drop_eq_getElem_cons (by omega)])
    have ha' : ∀ (a : List Ent) (x : Ent) (c : List Ent), logB (a ++ x :: c) = logB a ++ (x.enc ++ logB c) := fun a x c => by simp [logB]
    have hb : logB S.log = logB (S.log.take idx) ++ (S.log[idx].enc ++ logB (S.log.drop (idx + 1))) := (congrArg logB hs).trans (ha' _ _ _)
    rw [hb] at hl
    have hx := hl.right.left
    rw [logB_len, List.length_take, Nat.min_eq_left (by omega)] at hx
    have hrm := At.room hx
    rw [Ent.enc_len] at hrm
    have z := raw_index (el := 32) (lc := fl) (ld_ptr (raw_field (e := .var 0) (lc := fl) (a := 0) (EvE.var (i := 0) rfl) (hr.le (by omega))) h0 hE.id32 (by omega))
      (EvE.var (i := 1) (v := .int IntTy.u32 idx) rfl) rfl (hrm.le (by omega))
    exact ⟨_, ExS.call_dst (fn := Gen.tg3_errors_get) ha rfl rfl (ExS.seq (iteD c' (fun g => absurd g h) (fun _ => ExS.skip)) (ExS.ret z)),
      Or.inr ⟨S.log[idx], List.getElem?_eq_getElem (by omega), by rw [Nat.zero_add], by rw [Nat.zero_add] at hx; exact hx⟩⟩

theorem has_error_null {i : Nat} (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.null]) :
    ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 223 args) .normal ⟨lc.upd i (.int IntTy.i32 0), m, false⟩ :=
  ExS.call_dst (fn := Gen.tg3_errors_has_error) ha rfl rfl (ExS.ret (EvE.cond (bc := false) (EvE.var (i := 0) (v := .null) rfl) rfl (EvE.const _)))

theorem count_null {i : Nat} (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.null]) :
    ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 224 args) .normal ⟨lc.upd i (.int IntTy.u32 0), m, false⟩ :=
  ExS.call_dst (fn := Gen.tg3_errors_count) ha rfl rfl (ExS.ret (EvE.cond (bc := false) (EvE.var (i := 0) (v := .null) rfl) rfl (EvE.cast (EvE.const _) rfl)))

theorem get_null {i idx : Nat} (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.null, .int IntTy.u32 idx]) :
    ExS Gen.prog ⟨lc, m, false⟩ (.call (some i) 225 args) .normal ⟨lc.upd i .null, m, false⟩ :=
  ExS.call_dst (fn := Gen.tg3_errors_get) ha rfl rfl (ExS.seq_ret (ExS.ite (bc := true)
    (EvE.lor_true (evLnotNull (EvE.var (i := 0) rfl)) (truthy_boolVal true)) (truthy_boolVal true) (ExS.ret (EvE.const _))))

end GlTF.C.Proofs.ErrStack
