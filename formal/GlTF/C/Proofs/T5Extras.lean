/-
  T5: `tg3__zero`, and the conversion of extras and extensions. The contents of
  extras are not part of `Model`, so these theorems are about safety: the
  functions terminate without undefined behaviour and write only their output.
-/
import GlTF.C.Proofs.T5Array

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace World
variable {w : World}

/-! ### `tg3__zero` -/

/-- `n` zero bytes. -/
def Zs (q qo n : Nat) (m : Mem) : Prop :=
  ∃ blk, m q = some blk ∧ qo + n ≤ blk.length ∧ ∀ i, qo ≤ i → i < qo + n → blk[i]? = some 0

theorem encodeLE_zero : ∀ k, encodeLE k 0 = List.replicate k 0
  | 0 => rfl
  | k + 1 => by simp [encodeLE, encodeLE_zero k, List.replicate_succ]

theorem Zs.at {q qo n d k : Nat} {m : Mem} (h : Zs q qo n m) (h1 : qo ≤ d) (h2 : d + k ≤ qo + n) :
    At m q d (encodeLE k 0) := by
  obtain ⟨blk, hm, hl, hz⟩ := h
  refine ⟨blk, hm, by simp; omega, ?_⟩
  rw [encodeLE_zero]
  apply List.ext_getElem?
  intro i
  simp only [List.length_replicate]
  by_cases hi : i < k
  · rw [List.getElem?_take_of_lt hi, List.getElem?_drop, hz _ (by omega) (by omega),
      List.getElem?_replicate, if_pos hi]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

theorem zero_call {m : Mem} {A : Arena} {c : Block} {q qo n : Nat} {lc : Locals} {args : List Expr}
    (S : w.St m A c) (O : w.Out m A q qo n) (hn : n < 18446744073709551616)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr q qo, .int IntTy.u64 n]) :
    ∃ m' A' c', ExS Gen.prog ⟨lc, m, false⟩ (.call none 141 args) .normal ⟨lc, m', false⟩ ∧
      w.To m A c m' A' c' (Reg q qo n) ∧ Zs q qo n m' := by
  let l1 := ((frameLocals [0, 1] [.ptr q qo, .int IntTy.u64 n]).upd 2 (.ptr q qo)).upd 3 (.int IntTy.u64 0)
  have hL : ∀ (i k : Nat) (lc : Locals), (k = i ∧ lc 1 = some (.int IntTy.u64 n) ∧ lc 2 = some (.ptr q qo) ∧
      lc 3 = some (.int IntTy.u64 i)) → lc 3 = some (.int IntTy.u64 i) := fun _ _ _ h => h.2.2.2
  obtain ⟨out, lc', m', A', c', hx, T, hr⟩ := fill_loop (w := w) (α := Unit) (sz := 1) (n := n) (b := q)
    (o := qo) (vi := 3) (vn := 1) (r0 := none) (specs := fun _ => some ())
    (C := fun q qo _ m => At m q qo [0])
    (body := .store (.int ⟨8, false⟩) (.index (.var 2) (.var 3) 1)
      (.cast ⟨8, false⟩ (.const (.int IntTy.i32 0))))
    (L := fun i k lc => k = i ∧ lc 1 = some (.int IntTy.u64 n) ∧ lc 2 = some (.ptr q qo) ∧
      lc 3 = some (.int IntTy.u64 i))
    (M := fun i k lc => k = i + 1 ∧ lc 1 = some (.int IntTy.u64 n) ∧ lc 2 = some (.ptr q qo) ∧
      lc 3 = some (.int IntTy.u64 i)) hn hL (fun _ _ _ h => h.2.1) (fun _ _ _ h => h.2.2.2)
    (fun i k lc h => ⟨h.1, h.2.1, h.2.2.1, rfl⟩)
    (by
      rintro i k lc m A c hi _ ⟨rfl, h1, h2, h3⟩ S O
      obtain ⟨m', hx, T, a⟩ := store_step (k := 1) (v := 0) (x := .int ⟨8, false⟩ 0)
        (ty := .int ⟨8, false⟩) S O (by omega) (ev_index O h2 h3) (EvE.cast (t := ⟨8, false⟩) (EvE.const (.int IntTy.i32 0)) rfl)
        (fun blk h1 h2 => store_int m q _ blk h1 ⟨8, false⟩ 0 h2)
      exact ⟨_, _, _, hx, Or.inl ⟨Or.inl rfl, ⟨rfl, h1, h2, h3⟩, A, c, (), T,
        O.holds T a (Nat.le_refl _) (by simp), fun _ => rfl⟩⟩)
    (lc0 := l1) S (by simpa using O) ⟨rfl, rfl, rfl, rfl⟩
  have T' : w.To m A c m' A' c' (Reg q qo n) := by simpa using T
  rcases hr with ⟨rfl, items, _, ⟨hk, _⟩, hH, _⟩ | ⟨⟨_, h, _⟩, _⟩
  · have hE := hH.now T.st.env.own
    have hz : Zs q qo n m' := by
      obtain ⟨blk, h⟩ := (O.next T').ex
      refine ⟨blk, h.mem, h.len, fun i h1 h2 => ?_⟩
      have := (hE (i - qo) (by omega)).get h.mem
      have h3 := congrArg (·[0]?) this.2
      simpa [show qo + (i - qo) = i by omega] using h3
    refine ⟨m', A', c', ExS.call_any (fn := Gen.tg3__zero) ha rfl rfl (?_ : ExS _ _ _ .normal ⟨lc', m', false⟩)
      (Or.inl rfl), T', hz⟩
    exact ExS.seq (ExS.set (EvE.var rfl)) (ExS.seq (ExS.set (EvE.cast (EvE.const _) rfl)) hx)
  · cases h

/-! ### Allocate, fill and publish -/

/-- The shape shared by `tg3__json_to_value` and `tg3__parse_extensions`. -/
def fillTail (vn vk va vi sz offP offC : Nat) (path : Expr) (body : Stmt) : Stmt :=
  .seq (.ite (.bin .eq (some IntTy.u64) (.var vn) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (.ret none) .skip)
    (.seq (.call (some vk) 136 [.var 0, .var vn, .const (.int IntTy.u64 sz), path])
      (.seq (.ite (.un .lnot IntTy.i32 (.var vk)) (.ret none) .skip)
        (.seq (.call (some va) 133 [.var 0, .bin .mul (some IntTy.u64) (.var vn) (.const (.int IntTy.u64 sz)), path])
          (.seq (.ite (.un .lnot IntTy.i32 (.var va)) (.ret none) .skip)
            (.seq (.seq (.set vi (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (forS vi vn body))
              (.seq (.store .ptr (.field (.var 2) offP) (.var va))
                (.store (.int IntTy.u32) (.field (.var 2) offC) (.cast IntTy.u32 (.var vn)))))))))

structure XLoc (w : World) (vn va vi q qo n b o : Nat) (p : Val) (i : Nat) (lc : Locals) : Prop where
  h0 : lc 0 = some (.ptr w.cb 0)
  h1 : lc 1 = some p
  h2 : lc 2 = some (.ptr q qo)
  hn : lc vn = some (.int IntTy.u64 n)
  ha : lc va = some (.ptr b o)
  hi : lc vi = some (.int IntTy.u64 i)

/-- Some outcome of a `void` body that only writes its output region. -/
def Quiet (w : World) (m : Mem) (A : Arena) (c : Block) (lc : Locals) (st : Stmt) (q qo n : Nat) : Prop :=
  ∃ o lc' m' A' c', ExS Gen.prog ⟨lc, m, false⟩ st o ⟨lc', m', false⟩ ∧ (o = .normal ∨ o = .ret none) ∧
    w.To m A c m' A' c' (Reg q qo n)

theorem fillTail_exs {vn vk va vi sz offP offC N n q qo : Nat} {path : Expr} {pv p : Val} {body : Stmt}
    {m : Mem} {A : Arena} {c : Block} {lc : Locals} (S : w.St m A c) (O : w.Out m A q qo N)
    (h0 : lc 0 = some (.ptr w.cb 0)) (h1 : lc 1 = some p) (h2 : lc 2 = some (.ptr q qo))
    (hn : lc vn = some (.int IntTy.u64 n)) (hn64 : n < 18446744073709551616) (hsz : 0 < sz)
    (hv : 2 < vn ∧ 2 < vk ∧ 2 < va ∧ 2 < vi ∧ vn ≠ vk ∧ vn ≠ va ∧ vn ≠ vi ∧ vi ≠ va)
    (hp : ∀ lc m, EvE Gen.prog ⟨lc, m, false⟩ path pv) (hP : offP + 8 ≤ N) (hC : offC + 4 ≤ N)
    (hbody : ∀ i lc m A c b o, i < n → w.XLoc vn va vi q qo n b o p i lc → w.St m A c →
      w.Out m A b (o + i * sz) sz → ∃ lc' m' A' c', ExS Gen.prog ⟨lc, m, false⟩ body .normal ⟨lc', m', false⟩ ∧
        w.XLoc vn va vi q qo n b o p i lc' ∧ w.To m A c m' A' c' (Reg b (o + i * sz) sz)) :
    w.Quiet m A c lc (fillTail vn vk va vi sz offP offC path body) q qo N := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := hv
  have e0 := evEqU64 (s := ⟨lc, m, false⟩) (EvE.var hn)
    (EvE.cast (t := IntTy.u64) (EvE.const (.int IntTy.i32 0)) vfree_cast_u64_i32_zero) hn64 (by decide)
  by_cases hz : n = 0
  · exact ⟨_, _, _, A, c, ExS.seq_ret (ExS.ite (bc := true) e0 (by simp [hz, truthy_boolVal]) ExS.ret_none),
      Or.inr rfl, S.refl _⟩
  have x1 := ExS.ite (p := Gen.prog) (a := .ret none) (b := .skip) (bc := false) e0
    (by simp [hz, truthy_boolVal]) ExS.skip
  obtain ⟨m1, c1, bb, x2, T1, hb⟩ := count_call (d := vk) (path := pv) (n := n) (sz := sz) S hsz
    (EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var hn) (EvArgs.cons (EvE.const _) (EvArgs.cons (hp _ _) EvArgs.nil))))
  have hk := ev_lnot (EvE.var (p := Gen.prog) (s := ⟨lc.upd vk (boolVal bb), m1, false⟩) (i := vk)
    (v := boolVal bb) (by simp [Locals.upd]))
  rcases hb with ⟨rfl, hn32, hmul⟩ | ⟨rfl, he⟩
  rotate_left
  · exact ⟨_, _, _, A, c1, ExS.seq x1 (ExS.seq x2 (ExS.seq_ret (ExS.ite (bc := true) hk rfl ExS.ret_none))),
      Or.inr rfl, T1.ofNil⟩
  have x3 := ExS.ite (p := Gen.prog) (a := .ret none) (b := .skip) (bc := false) hk rfl ExS.skip
  have g0 : (lc.upd vk (boolVal true)) 0 = some (.ptr w.cb 0) := by simp [Locals.upd, h0]; omega
  have gn : (lc.upd vk (boolVal true)) vn = some (.int IntTy.u64 n) := by simp [Locals.upd, hn, v5]
  obtain ⟨r, m2, A2, c2, x4, T2, hr⟩ := alloc_call (d := va) (path := pv) (n := n * sz)
    (lc := lc.upd vk (boolVal true))
    (args := [.var 0, .bin .mul (some IntTy.u64) (.var vn) (.const (.int IntTy.u64 sz)), path])
    T1.st hmul (Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero hz) hsz))
    (EvArgs.cons (EvE.var g0) (EvArgs.cons (ev_mulU64 (EvE.var gn) (EvE.const _) hmul)
      (EvArgs.cons (hp _ _) EvArgs.nil)))
  have T12 : w.To m A c m2 A2 c2 Nil := T1.trans T2 fun _ _ _ _ h => h
  rcases hr with ⟨rfl, he, _⟩ | ⟨b, o, rfl, rfl, OB, hb32, ho32, hnew⟩
  · have ha := evLnotNull (EvE.var (p := Gen.prog)
      (s := ⟨(lc.upd vk (boolVal true)).upd va (resVal none), m2, false⟩) (i := va) (by simp [Locals.upd, resVal]))
    exact ⟨_, _, _, A2, c2, ExS.seq x1 (ExS.seq x2 (ExS.seq x3 (ExS.seq x4 (ExS.seq_ret
      (ExS.ite (bc := true) ha rfl ExS.ret_none))))), Or.inr rfl, T12.ofNil⟩
  have ha : EvE Gen.prog ⟨(lc.upd vk (boolVal true)).upd va (.ptr b o), m2, false⟩
      (.un .lnot IntTy.i32 (.var va)) (boolVal false) := evLnotPtr (b := b) (o := o) (EvE.var (by simp [Locals.upd]))
  have x5 := ExS.ite (p := Gen.prog) (a := .ret none) (b := .skip) (bc := false) ha rfl ExS.skip
  have x6 := ExS.set (p := Gen.prog) (s := ⟨(lc.upd vk (boolVal true)).upd va (.ptr b o), m2, false⟩)
    (i := vi) (EvE.cast (t := IntTy.u64) (EvE.const (.int IntTy.i32 0)) vfree_cast_u64_i32_zero)
  have hL0 : w.XLoc vn va vi q qo n b o p 0
      (((lc.upd vk (boolVal true)).upd va (.ptr b o)).upd vi (.int IntTy.u64 0)) := by
    constructor <;> simp only [Locals.upd] <;> repeat' split
    all_goals first | rfl | assumption | omega | (exfalso; simp_all; done)
  obtain ⟨out, l3, m3, A3, c3, x7, T3, hout⟩ := fill_loop (w := w) (α := Unit) (C := fun _ _ _ _ => True)
    (sz := sz) (n := n) (b := b) (o := o) (vi := vi) (vn := vn) (r0 := none) (specs := fun _ => some ())
    (body := body) (L := fun i k lc => k = i ∧ w.XLoc vn va vi q qo n b o p i lc)
    (M := fun i k lc => k = i + 1 ∧ w.XLoc vn va vi q qo n b o p i lc) hn64
    (fun _ _ _ h => h.2.hi) (fun _ _ _ h => h.2.hn) (fun _ _ _ h => h.2.hi)
    (fun i k lc h => ⟨h.1, by
      obtain ⟨_, ⟨h0, h1, h2, h3, h4, h5⟩⟩ := h
      constructor <;> simp only [Locals.upd] <;> repeat' split
      all_goals first | rfl | assumption | omega | (exfalso; simp_all; done)⟩)
    (by
      rintro i k lc m A c hi _ ⟨rfl, hl⟩ S' O'
      obtain ⟨lc', m', A', c', hx, hl', T⟩ := hbody _ lc m A c b o hi hl S' O'
      exact ⟨_, lc', m', hx, Or.inl ⟨Or.inl rfl, ⟨rfl, hl'⟩, A', c', (), T, fun _ _ _ _ => fun _ _ => trivial, fun _ => rfl⟩⟩)
    T2.st OB ⟨rfl, hL0⟩
  have T123 : w.To m A c m3 A3 c3 Nil := T12.trans T3 fun x i hx ho h => by
    obtain ⟨rfl, h1, h2⟩ := h
    exact hnew i h1 h2 (T1.step.old T1.st.env.nodup hx ho)
  rcases hout with ⟨rfl, items, hle, ⟨hk, hL⟩, _⟩ | ⟨⟨_, h, _⟩, _⟩
  rotate_left
  · cases h
  have O3 := O.next T123
  obtain ⟨m4, x8, T4, _⟩ := store_p (vE := .var va) T3.st (O3.sub (qo' := qo + offP) (by omega) (by omega))
    (O3.ev_field (EvE.var hL.h2) (by omega)) (EvE.var hL.ha)
  have O4 := O3.next T4
  obtain ⟨m5, x9, T5, _⟩ := store_u32 (vE := .cast IntTy.u32 (.var vn)) T4.st
    (O4.sub (qo' := qo + offC) (by omega) (by omega))
    (O4.ev_field (EvE.var hL.h2) (by omega)) (EvE.cast (EvE.var hL.hn) (cast_u32_u64 hn32))
  refine ⟨_, _, _, A3, c3, ExS.seq x1 (ExS.seq x2 (ExS.seq x3 (ExS.seq x4 (ExS.seq x5 (ExS.seq
    (ExS.seq x6 x7) (ExS.seq x8 x9)))))), Or.inl rfl, ?_⟩
  exact ((T123.ofNil (R := Reg q qo N)).trans T4 fun x i _ _ h =>
    ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩).trans T5 fun x i _ _ h =>
    ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩

/-! ### `tg3__json_to_value` -/

def typeEqJ (j t : Nat) : Expr :=
  .bin .eq (some IntTy.u32) (.cast IntTy.u32 (.load (.int IntTy.u32) (.field (.var j) 0)))
    (.cast IntTy.u32 (.const (.int IntTy.i32 t)))

theorem evalBin_eq_u32' (a c : Nat) (ha : a < 4294967296) (hc : c < 4294967296) :
    evalBin .eq (some IntTy.u32) (.int IntTy.u32 a) (.int IntTy.u32 c) = .ok (boolVal (decide (a = c))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem typeEqJ_ev {lc : Locals} {m : Mem} {j b o : Nat} {v : Value} {ids : List Nat}
    (hj : lc j = some (.ptr b o)) (h : ValAt m b o v ids) (t : Nat) (ht : t < 7) :
    EvE Gen.prog ⟨lc, m, false⟩ (typeEqJ j t) (boolVal (decide (valTypeCode v = t))) := by
  obtain ⟨blk, hm, hbl, hf⟩ := valAt_type h
  exact EvE.bin (EvE.cast (evLoadU32Fld (ro := false) (evFieldVar (o := 0) hj hm (by omega)) hm hf)
    (vfree_cast_u32_self _ hf.2.2)) (EvE.cast (EvE.const (.int IntTy.i32 t))
      (vfree_cast_u32_i32 t (by omega))) (evalBin_eq_u32' _ t hf.2.2 (by omega))

/-- Payload loads of a value; the loaded bits do not matter here. -/
theorem payload_load {lc : Locals} {m : Mem} {j b o : Nat} {v : Value} {ids : List Nat}
    (hj : lc j = some (.ptr b o)) (h : ValAt m b o v ids) :
    (∀ t : IntTy, t.bytes ≤ 8 → ∃ n, EvE Gen.prog ⟨lc, m, false⟩
      (.load (.int t) (.field (.field (.var j) 8) 0)) (.int t n)) ∧
    ∃ n, EvE Gen.prog ⟨lc, m, false⟩ (.load .f64 (.field (.field (.var j) 8) 0)) (.f64 n) := by
  obtain ⟨blk, hm, hbl, hf⟩ := valAt_type h
  have he : EvE Gen.prog ⟨lc, m, false⟩ (.field (.field (.var j) 8) 0) (.ptr b (o + 8)) :=
    EvE.field (evFieldVar (o := 8) hj hm (by omega)) (by
      simp only [ptrAddN, hm, Nat.add_zero]; rw [if_pos (by omega)])
  exact ⟨fun t ht => ⟨decodeLE ((blk.drop (o + 8)).take t.bytes), EvE.load he (by
      simp only [load, readBytes, hm, Ty.size, show o + 8 + t.bytes ≤ blk.length by omega, if_true,
        Res.bind_eq, Res.bind_ok]; rfl)⟩,
    ⟨decodeLE ((blk.drop (o + 8)).take 8), EvE.load he (by
      simp only [load, readBytes, hm, Ty.size, show o + 8 + 8 ≤ blk.length by omega, if_true,
        Res.bind_eq, Res.bind_ok]; rfl)⟩⟩

/-- `out->type = tag; rest` where `rest` writes only the output. -/
theorem quiet_tag {m : Mem} {A : Arena} {c : Block} {lc : Locals} {q qo t : Nat} {rest : Stmt}
    (S : w.St m A c) (O : w.Out m A q qo 80) (h2 : lc 2 = some (.ptr q qo)) (ht : t < 4294967296)
    (hc : evalCast IntTy.u32 (.int IntTy.i32 t) = .ok (.int IntTy.u32 t))
    (hr : ∀ m1, w.St m1 A c → w.Out m1 A q qo 80 → w.Quiet m1 A c lc rest q qo 80) :
    w.Quiet m A c lc (.seq (.store (.int IntTy.u32) (.field (.var 2) 0)
      (.cast IntTy.u32 (.const (.int IntTy.i32 t)))) rest) q qo 80 := by
  obtain ⟨m1, x1, T1, _⟩ := store_u32 S (O.sub (qo' := qo + 0) (by omega) (by omega))
    (O.ev_field (EvE.var h2) (by omega)) (EvE.cast (EvE.const _) hc)
  obtain ⟨o, lc', m2, A2, c2, x2, ho, T2⟩ := hr m1 T1.st (O.next T1)
  exact ⟨o, lc', m2, A2, c2, ExS.seq x1 x2, ho,
    (T1.mono fun x i _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩).trans T2
      fun _ _ _ _ h => h⟩

theorem quiet_store {m : Mem} {A : Arena} {c : Block} {lc : Locals} {q qo d k N : Nat} {ty : Ty}
    {pE vE : Expr} (O : w.Out m A q qo N) (hd : d + k ≤ N)
    (h : ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.store ty pE vE) .normal ⟨lc, m', false⟩ ∧
      w.To m A c m' A c (Reg q (qo + d) k) ∧ ∃ v, At m' q (qo + d) (encodeLE k v)) :
    w.Quiet m A c lc (.store ty pE vE) q qo N := by
  obtain ⟨m', hx, T, _⟩ := h
  exact ⟨_, _, _, A, c, hx, Or.inl rfl,
    T.mono fun x i _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩⟩

theorem Quiet.ite {m : Mem} {A : Arena} {c : Block} {lc : Locals} {q qo N : Nat} {e : Expr} {x : Bool}
    {a b : Stmt} (he : EvE Gen.prog ⟨lc, m, false⟩ e (boolVal x))
    (h1 : x = true → w.Quiet m A c lc a q qo N) (h2 : x = false → w.Quiet m A c lc b q qo N) :
    w.Quiet m A c lc (.ite e a b) q qo N := by
  cases x with
  | true =>
    obtain ⟨o, lc', m', A', c', hx, h⟩ := h1 rfl
    exact ⟨o, lc', m', A', c', ExS.ite (bc := true) he rfl hx, h⟩
  | false =>
    obtain ⟨o, lc', m', A', c', hx, h⟩ := h2 rfl
    exact ⟨o, lc', m', A', c', ExS.ite (bc := false) he rfl hx, h⟩

theorem Quiet.skip {m : Mem} {A : Arena} {c : Block} {lc : Locals} {q qo N : Nat} (S : w.St m A c) :
    w.Quiet m A c lc .skip q qo N := ⟨_, _, _, A, c, ExS.skip, Or.inl rfl, S.refl _⟩

/-- A call that writes the bytes `d .. d + k` of the output. -/
theorem quiet_call {α : Type} {m : Mem} {A : Arena} {c : Block} {lc : Locals} {q qo d k N : Nat} {st : Stmt}
    {C : Nat → Nat → α → Mem → Prop} {spec : Option α} (hd : d + k ≤ N)
    (h : ∃ m', ExS Gen.prog ⟨lc, m, false⟩ st .normal ⟨lc, m', false⟩ ∧ w.Res m A c m' q (qo + d) k C spec) :
    w.Quiet m A c lc st q qo N := by
  obtain ⟨m', hx, A', c', _, T, _⟩ := h
  exact ⟨_, _, _, A', c', hx, Or.inl rfl,
    T.mono fun x i _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩⟩

/-- A call that writes only `n` bytes at `(q, qo)`. -/
def QCall (w : World) (m : Mem) (A : Arena) (c : Block) (lc : Locals) (st : Stmt) (q qo n : Nat) : Prop :=
  ∃ m' A' c', ExS Gen.prog ⟨lc, m, false⟩ st .normal ⟨lc, m', false⟩ ∧ w.To m A c m' A' c' (Reg q qo n)

theorem Quiet.call {m : Mem} {A : Arena} {c : Block} {lc : Locals} {args : List Expr} {vs : List Val}
    {f q qo n : Nat} {fn : Func} (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args vs) (hf : Gen.prog f = some fn)
    (hl : fn.params.length = vs.length) (h : w.Quiet m A c (frameLocals fn.params vs) fn.body q qo n) :
    w.QCall m A c lc (.call none f args) q qo n := by
  obtain ⟨o, lc', m', A', c', hx, ho, T⟩ := h
  exact ⟨m', A', c', ExS.call ha hf hl hx ho, T⟩

theorem Quiet.seq {m m1 : Mem} {A A1 : Arena} {c c1 : Block} {lc lc1 : Locals} {a b : Stmt} {q qo N : Nat}
    (hx : ExS Gen.prog ⟨lc, m, false⟩ a .normal ⟨lc1, m1, false⟩) (T : w.To m A c m1 A1 c1 (Reg q qo N))
    (h : w.Quiet m1 A1 c1 lc1 b q qo N) : w.Quiet m A c lc (.seq a b) q qo N := by
  obtain ⟨o, lc', m', A', c', hy, ho, T'⟩ := h
  exact ⟨o, lc', m', A', c', ExS.seq hx hy, ho, T.trans T' fun _ _ _ _ h => h⟩

theorem type_neg {v : Value} {t : Nat} (h : decide (valTypeCode v = t) = false) : valTypeCode v ≠ t := by
  simpa using h
theorem type_pos {v : Value} {t : Nat} (h : decide (valTypeCode v = t) = true) : valTypeCode v = t := by
  simpa using h

/-- The value member of an entry, and its key, as read through a local. -/
theorem entry_ev {lc : Locals} {m : Mem} {A : Arena} {c : Block} {j ab i : Nat} {ablk : Block}
    {es : List (Bytes × Value)} {k : Bytes} {v : Value} {ids : List Nat} (S : w.St m A c)
    (hj : lc j = some (.ptr ab (24 * i))) (hm : m ab = some ablk) (hl : ObjListAt m ab 0 es ids)
    (hJ : ∀ x ∈ ids, w.J x) (hi : es[i]? = some (k, v)) (hk : k.length < 4294967296)
    (hf : TreeFits v) (hs : Small v) :
    (∃ kp, EvE Gen.prog ⟨lc, m, false⟩ (.load .ptr (.field (.var j) 0)) kp ∧
      ((kp = .null ∧ k = []) ∨ ∃ sb so, kp = .ptr sb so ∧ At m sb so k ∧ w.J sb)) ∧
    EvE Gen.prog ⟨lc, m, false⟩ (.cast IntTy.u32 (.load (.int IntTy.u64) (.field (.var j) 8)))
      (.int IntTy.u32 k.length) ∧
    ∃ vp, vp < 4294967295 ∧ Fld ablk (24 * i + 16) (ptrPack (.ptr vp 0)) ∧ 24 * i + 24 ≤ ablk.length ∧
      w.JV (.ptr vp 0) (some v) := by
  obtain ⟨g1, g2, _, vp, vids, g4, g5, g6, g7, g8⟩ := objListAt_get hm hl hi
  simp only [Nat.zero_add] at g1 g2 g5
  refine ⟨?_, EvE.cast (evLoadFld (evFieldVar (o := 8) hj hm (by omega)) hm g2) (cast_u32_u64 hk),
    vp, g4, g5, g1,
    JV.of S ⟨vp, 0, vids, rfl, g6, hJ _ g7, fun x hx => hJ _ (g8 x hx)⟩
      (fun u hu => by cases hu; exact hf) (fun u hu => by cases hu; exact hs)⟩
  have he := evFieldVar (rr := false) (o := 0) hj hm (by omega)
  rcases objListAt_key hm hl hi with ⟨rfl, h0⟩ | ⟨kb, kblk, a1, a2, a3, a4, a5, a6⟩
  · simp only [Nat.zero_add] at h0
    exact ⟨.null, by simpa [optPtr] using evLoadFldPtr (x := none) he hm h0 (by simp), Or.inl ⟨rfl, rfl⟩⟩
  · simp only [Nat.zero_add] at a5
    refine ⟨.ptr kb 0, vfree_evLoadPtrAt he hm a5 a1, Or.inr ⟨kb, 0, rfl, ⟨kblk, a2, by omega, ?_⟩, hJ _ a6⟩⟩
    have := congrArg (List.take k.length) a4
    rw [List.take_take, Nat.min_eq_left (by omega)] at this
    simpa using this

theorem json_to_value_quiet : ∀ (sz : Nat) {v : Value}, sizeOf v ≤ sz → ∀ {m : Mem} {A : Arena} {c : Block}
    {q qo : Nat} {p : Val} {lc : Locals} {args : List Expr}, w.St m A c → w.Out m A q qo 80 → w.JV p (some v) →
    EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0, p, .ptr q qo] →
    w.QCall m A c lc (.call none 145 args) q qo 80 := by
  intro sz
  induction sz with
  | zero => intro v h; cases v <;> simp at h
  | succ sz ih =>
    intro v hsz m A c q qo p lc args S O hp ha
    refine Quiet.call (fn := Gen.tg3__json_to_value) ha rfl rfl ?_
    generalize hlc : frameLocals [0, 1, 2] [.ptr w.cb 0, p, .ptr q qo] = l
    have h0 : l 0 = some (.ptr w.cb 0) := by rw [← hlc]; rfl
    have h1 : l 1 = some p := by rw [← hlc]; rfl
    have h2 : l 2 = some (.ptr q qo) := by rw [← hlc]; rfl
    show w.Quiet m A c (frameLocals [0, 1, 2] _) _ q qo 80
    rw [hlc]
    obtain ⟨m1, A1, c1, x1, T1, _⟩ := zero_call (lc := l) (args := [.var 2, .const (.int IntTy.u64 80)]) S O
      (by omega) (EvArgs.cons (EvE.var h2) (EvArgs.cons (EvE.const _) EvArgs.nil))
    refine Quiet.seq x1 T1 ?_
    clear x1 ha
    have S1 := T1.st
    have O1 := O.next T1
    obtain ⟨b, o, ids, rfl, hval, hJb, hJi⟩ := hp.at S1
    refine Quiet.seq (ExS.ite (bc := false) (evLnotPtr (EvE.var h1)) rfl ExS.skip) (S1.refl _) ?_
    have hty := fun t ht => typeEqJ_ev (lc := l) h1 hval t ht
    have hpay := payload_load (lc := l) h1 hval
    refine Quiet.ite (hty 1 (by omega)) (fun _ => ?_) fun n1 => ?_
    · refine quiet_tag S1 O1 h2 (by omega) rfl fun m2 S2 O2 => ?_
      have hval2 := (hp.at S2)
      obtain ⟨b', o', ids', e, hval2, _⟩ := hval2; cases e
      obtain ⟨n, hn⟩ := (payload_load (lc := l) h1 hval2).1 IntTy.i32 (by decide)
      refine quiet_store (d := 8) (k := 4) O2 (by omega) ?_
      obtain ⟨k, hk⟩ : ∃ k, EvE Gen.prog ⟨l, m2, false⟩
          (.cond (.load (.int IntTy.i32) (.field (.field (.var 1) 8) 0)) (.const (.int IntTy.i32 1))
            (.const (.int IntTy.i32 0))) (.int IntTy.i32 k) := by
        cases ht : decide (n ≠ 0) with
        | true => exact ⟨1, EvE.cond hn (bc := true) (by simp [truthy] at ht ⊢; exact ht) (EvE.const _)⟩
        | false => exact ⟨0, EvE.cond hn (bc := false) (by simp [truthy] at ht ⊢; exact ht) (EvE.const _)⟩
      obtain ⟨m3, y, T, a⟩ := store_i32 (v := k)
        (vE := .cond (.load (.int IntTy.i32) (.field (.field (.var 1) 8) 0)) (.const (.int IntTy.i32 1))
          (.const (.int IntTy.i32 0))) S2 (O2.sub (qo' := qo + 8) (by omega) (by omega))
        (O2.ev_field (EvE.var h2) (by omega)) hk
      exact ⟨m3, y, T, _, a⟩
    refine Quiet.ite (hty 2 (by omega)) (fun _ => ?_) fun n2 => ?_
    · refine quiet_tag S1 O1 h2 (by omega) rfl fun m2 S2 O2 => ?_
      obtain ⟨b', o', ids', e, hval2, _⟩ := hp.at S2; cases e
      obtain ⟨n, hn⟩ := (payload_load (lc := l) h1 hval2).1 ⟨64, true⟩ (by decide)
      refine quiet_store (d := 8) (k := 8) O2 (by omega) ?_
      obtain ⟨m3, y, T, a⟩ := store_step (k := 8) (v := n) (ty := .int ⟨64, true⟩) S2
        (O2.sub (qo' := qo + 8) (by omega) (by omega)) (by omega) (O2.ev_field (EvE.var h2) (by omega)) hn
        (fun blk h1 h2 => store_int m2 q _ blk h1 ⟨64, true⟩ n h2)
      exact ⟨m3, y, T, _, a⟩
    refine Quiet.ite (hty 3 (by omega)) (fun _ => ?_) fun n3 => ?_
    · refine quiet_tag S1 O1 h2 (by omega) rfl fun m2 S2 O2 => ?_
      obtain ⟨b', o', ids', e, hval2, _⟩ := hp.at S2; cases e
      obtain ⟨n, hn⟩ := (payload_load (lc := l) h1 hval2).2
      refine quiet_store (d := 8) (k := 8) O2 (by omega) ?_
      obtain ⟨m3, y, T, a⟩ := store_f64 S2 (O2.sub (qo' := qo + 8) (by omega) (by omega))
        (O2.ev_field (EvE.var h2) (by omega)) hn
      exact ⟨m3, y, T, _, a⟩
    refine Quiet.ite (hty 4 (by omega)) (fun h4 => ?_) fun n4 => ?_
    · refine quiet_tag S1 O1 h2 (by omega) rfl fun m2 S2 O2 => ?_
      have h4 := type_pos h4
      cases v with
      | string s =>
        obtain ⟨⟨sp, e1, hs⟩, e2⟩ := str_payload (lc := l) (j := 1) S2 h1 hp
        exact quiet_call (d := 16) (k := 16) (by omega) (ctx_str_call (lc := l) S2
          (O2.sub (qo' := qo + 16) (by omega) (by omega)) (hp.small _ rfl).str
          (EvArgs.cons (EvE.var (i := 0) h0) (EvArgs.cons e1 (EvArgs.cons e2
            (EvArgs.cons (O2.ev_field (EvE.var h2) (by omega)) EvArgs.nil)))) hs)
      | _ => simp [valTypeCode] at h4
    refine Quiet.ite (hty 5 (by omega)) (fun h5 => ?_) fun n5 => ?_
    · refine quiet_tag S1 O1 h2 (by omega) rfl fun m2 S2 O2 => ?_
      have h5 := type_pos h5
      cases v with
      | array vs =>
        obtain ⟨l', hs⟩ := array_size_exs (ro := false) (hp.at S2).at
        refine Quiet.seq (ExS.call_dst (d := 3) (s := ⟨l, m2, false⟩) (s' := ⟨l', m2, false⟩)
          (fn := Gen.tg3json_array_size) (EvArgs.cons (EvE.var h1) EvArgs.nil) rfl rfl hs) (S2.refl _) ?_
        refine fillTail_exs (vn := 3) (vk := 5) (va := 6) (vi := 4) (sz := 80) (offP := 32) (offC := 40)
          (n := vs.length) (pv := .ptr 4096 4283) (path := .const (.ptr 4096 4283)) (p := .ptr b o)
          S2 O2 h0 h1 h2 rfl (jv_len hp) (by omega) (by omega) (fun _ _ => EvE.const _) (by omega) (by omega) ?_
        intro i lc m A c b' o' hi hl S O
        obtain ⟨r, hr, hrv⟩ := array_get_in_ev (s := ⟨lc, m, false⟩) (EvE.var hl.h1) (EvE.var hl.hi)
          (by have := jv_len hp; omega) (hp.at S)
        simp only [Option.map_some, Option.getD_some, arrItems, List.getElem?_eq_getElem hi] at hrv
        have hg := List.getElem?_eq_getElem hi
        obtain ⟨m', A', c', hx, T⟩ := ih (v := vs[i]) (by
            have := List.sizeOf_lt_of_mem (List.getElem_mem hi); simp at hsz; omega) S O
          (JV.of S hrv (fun u hu => by cases hu; exact (hp.fits _ rfl).elem hg)
            (fun u hu => by cases hu; exact (hp.small _ rfl).elem hg))
          (args := [.var 0, .call 123 [.var 1, .var 4], .index (.var 6) (.var 4) 80])
          (EvArgs.cons (EvE.var hl.h0) (EvArgs.cons hr (EvArgs.cons (ev_index O hl.ha hl.hi) EvArgs.nil)))
        exact ⟨lc, m', A', c', hx, hl, T⟩
      | _ => simp [valTypeCode] at h5
    refine Quiet.ite (hty 6 (by omega)) (fun h6 => ?_) fun n6 => Quiet.skip S1
    refine quiet_tag S1 O1 h2 (by omega) rfl fun m2 S2 O2 => ?_
    have h6 := type_pos h6
    cases v with
    | object es =>
      obtain ⟨l', hs⟩ := object_size_exs (ro := false) (hp.at S2).at
      have hlen : es.length < 18446744073709551616 := by
        obtain ⟨_, _, _, h, _⟩ := valAt_object hval; exact h.2.2
      refine Quiet.seq (ExS.call_dst (d := 3) (s := ⟨l, m2, false⟩) (s' := ⟨l', m2, false⟩)
        (fn := Gen.tg3json_object_size) (EvArgs.cons (EvE.var h1) EvArgs.nil) rfl rfl hs) (S2.refl _) ?_
      refine fillTail_exs (vn := 3) (vk := 5) (va := 7) (vi := 4) (sz := 96) (offP := 48) (offC := 56)
        (n := es.length) (pv := .ptr 4096 4283) (path := .const (.ptr 4096 4283)) (p := .ptr b o)
        S2 O2 h0 h1 h2 rfl hlen (by omega) (by omega) (fun _ _ => EvE.const _) (by omega) (by omega) ?_
      intro i lc m A c b' o' hi hl S O
      obtain ⟨b1, o1, ids1, e, hv1, hJ1, hJ2⟩ := hp.at S; cases e
      obtain ⟨ab, ablk, ids2, he, hma, hlst, hin, hsub⟩ := object_at_ev (s := ⟨lc, m, false⟩)
        (EvE.var hl.h1) (EvE.var hl.hi) hv1 hi
      have hg : es[i]? = some (es[i].1, es[i].2) := List.getElem?_eq_getElem hi
      have hsm := (hp.small _ rfl).entry hg
      have hft : TreeFits es[i].2 := by
        have := hp.fits _ rfl
        cases this with | object h => exact h _ (List.getElem_mem hi)
      have hl8 : w.XLoc 3 7 4 q qo es.length b' o' (.ptr b o) i (lc.upd 8 (.ptr ab (24 * i))) := by
        obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hl; exact ⟨a0, a1, a2, a3, a4, a5⟩
      obtain ⟨⟨kp, e1, hk⟩, e2, vp, hvp, hvf, hvl, hvj⟩ := entry_ev (lc := lc.upd 8 (.ptr ab (24 * i)))
        (j := 8) S rfl hma hlst (fun x hx => hJ2 x (hsub x hx)) hg hsm.1 hft hsm.2
      have hix := fun {m A} (O : w.Out m A b' (o' + i * 96) 96) =>
        ev_index (lc := lc.upd 8 (.ptr ab (24 * i))) O hl8.ha hl8.hi
      obtain ⟨m3, x3, hr3⟩ := ctx_str_call (lc := lc.upd 8 (.ptr ab (24 * i))) S
        (O.sub (qo' := o' + i * 96 + 0) (by omega) (by omega)) hsm.1
        (EvArgs.cons (EvE.var (i := 0) hl8.h0) (EvArgs.cons e1 (EvArgs.cons e2
          (EvArgs.cons (O.ev_field (hix O) (by omega)) EvArgs.nil)))) hk
      obtain ⟨A3, c3, _, T3, _⟩ := hr3
      have O3 := O.next T3
      have hma3 : m3 ab = some ablk := by
        have hj := hJ2 ab hin
        rw [(T3.st.ro ab hj).1, ← (S.ro ab hj).1, show m ab = _ from hma]
      obtain ⟨m4, A4, c4, x4, T4⟩ := ih (v := es[i].2) (by
          have h1 := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          have h2 : sizeOf es[i].2 < sizeOf es[i] := by cases es[i]; simp; omega
          simp at hsz; omega) (lc := lc.upd 8 (.ptr ab (24 * i))) T3.st
        (O3.sub (qo' := o' + i * 96 + 16) (n' := 80) (by omega) (by omega)) hvj
        (args := [.var 0, .load .ptr (.field (.var 8) 16), .field (.index (.var 7) (.var 4) 96) 16])
        (EvArgs.cons (EvE.var hl8.h0) (EvArgs.cons
          (vfree_evLoadPtrAt (evFieldVar (o := 16) rfl hma3 (by omega)) hma3 hvf hvp)
          (EvArgs.cons (O3.ev_field (hix O3) (by omega)) EvArgs.nil)))
      exact ⟨_, m4, A4, c4, ExS.seq (ExS.set he) (ExS.seq x3 x4), hl8,
        (T3.mono fun x i _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩).trans T4
          fun x i _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩⟩
    | _ => simp [valTypeCode] at h6

/-- Options of the parse context, as fixed for these proofs. -/
structure Opts (w : World) : Prop where
  skip : ∃ n, Fld32 w.c0 220 n
  noOrig : Fld32 w.c0 216 0

theorem St.fld32 {m : Mem} {A : Arena} {c : Block} (S : w.St m A c) {o v : Nat} (h : Fld32 w.c0 o v)
    (ho : o + 4 ≤ 284) : Fld32 c o v := by
  refine Fld32.congr h ?_ ?_
  · exact S.ctx.len
  · intro i h1 h2; exact (S.ctx.same i (Or.inl (by omega)))

theorem opt_ev {m : Mem} {A : Arena} {c : Block} {lc : Locals} (S : w.St m A c)
    (h0 : lc 0 = some (.ptr w.cb 0)) {a b v : Nat} (h : Fld32 w.c0 (a + b) v) (ho : a + b + 4 ≤ 284) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.i32) (.field (.field (.var 0) a) b)) (.int IntTy.i32 v) := by
  have hf := S.fld32 h ho
  have hl := S.env.ctxLen
  refine evLoadIntAt lc m false _ w.cb (a + b) c IntTy.i32 4 v (EvE.field (evFieldVar (o := a) h0 S.env.ctx
    (by omega)) (by simp only [ptrAddN, S.env.ctx]; rw [if_pos (by omega)]; simp)) rfl S.env.ctx hf.1 ?_ hf.2.1
  rw [show (256 : Nat) ^ 4 = 4294967296 by decide]; exact hf.2.2

theorem truthy_i32 (n : Nat) : truthy (.int IntTy.i32 n) = .ok (decide (n ≠ 0)) := by
  by_cases h : n = 0 <;> simp [truthy, h]

/-- `tg3__parse_extensions` -/
theorem extensions_quiet (hopt : w.Opts) {es : List (Bytes × Value)} {m : Mem} {A : Arena} {c : Block}
    {q qo : Nat} {p : Val} {lc : Locals} {args : List Expr} (S : w.St m A c) (O : w.Out m A q qo 72)
    (hp : w.JV p (some (.object es))) (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0, p, .ptr q qo]) :
    w.QCall m A c lc (.call none 146 args) q qo 72 := by
  refine Quiet.call (fn := Gen.tg3__parse_extensions) ha rfl rfl ?_
  generalize hlc : frameLocals [0, 1, 2] [.ptr w.cb 0, p, .ptr q qo] = l
  have h0 : l 0 = some (.ptr w.cb 0) := by rw [← hlc]; rfl
  have h1 : l 1 = some p := by rw [← hlc]; rfl
  have h2 : l 2 = some (.ptr q qo) := by rw [← hlc]; rfl
  show w.Quiet m A c (frameLocals [0, 1, 2] _) _ q qo 72
  rw [hlc]
  obtain ⟨l', hs⟩ := object_size_exs (ro := true) (hp.at S).at
  have hlen : es.length < 18446744073709551616 := by
    obtain ⟨_, _, _, _, hv, _⟩ := hp.at S
    obtain ⟨_, _, _, h, _⟩ := valAt_object hv; exact h.2.2
  refine Quiet.seq (ExS.set (i := 3) (EvE.call (s := ⟨l, m, false⟩) (fn := Gen.tg3json_object_size)
    (EvArgs.cons (EvE.var h1) EvArgs.nil) rfl rfl hs)) (S.refl _) ?_
  refine fillTail_exs (vn := 3) (vk := 6) (va := 5) (vi := 4) (sz := 96) (offP := 8) (offC := 16)
    (n := es.length) (pv := .ptr 4096 4290) (path := .const (.ptr 4096 4290)) (p := p)
    S O h0 h1 h2 rfl hlen (by omega) (by omega) (fun _ _ => EvE.const _) (by omega) (by omega) ?_
  intro i lc m A c b' o' hi hl S O
  obtain ⟨b1, o1, ids1, rfl, hv1, hJ1, hJ2⟩ := hp.at S
  obtain ⟨ab, ablk, ids2, he, hma, hlst, hin, hsub⟩ := object_at_ev (s := ⟨lc, m, false⟩)
    (EvE.var hl.h1) (EvE.var hl.hi) hv1 hi
  have hg : es[i]? = some (es[i].1, es[i].2) := List.getElem?_eq_getElem hi
  have hsm := (hp.small _ rfl).entry hg
  have hft : TreeFits es[i].2 := by
    have := hp.fits _ rfl
    cases this with | object h => exact h _ (List.getElem_mem hi)
  have hl8 : w.XLoc 3 5 4 q qo es.length b' o' (.ptr b1 o1) i (lc.upd 7 (.ptr ab (24 * i))) := by
    obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hl; exact ⟨a0, a1, a2, a3, a4, a5⟩
  have hix := fun {m A} (O : w.Out m A b' (o' + i * 96) 96) =>
    ev_index (lc := lc.upd 7 (.ptr ab (24 * i))) O hl8.ha hl8.hi
  obtain ⟨m2, A2, c2, x2, T2, _⟩ := zero_call (lc := lc.upd 7 (.ptr ab (24 * i)))
    (args := [.index (.var 5) (.var 4) 96, .const (.int IntTy.u64 96)]) S O (by omega)
    (EvArgs.cons (hix O) (EvArgs.cons (EvE.const _) EvArgs.nil))
  have O2 := O.next T2
  have hmaj := fun {m A c} (S' : w.St m A c) => show m ab = some ablk by
    have hj := hJ2 ab hin
    rw [(S'.ro ab hj).1, ← (S.ro ab hj).1]; exact hma
  have hlst2 : ObjListAt m2 ab 0 es ids2 := hlst.congr (by rw [hmaj T2.st]; exact hma.symm) fun x hx => by
    have hj := hJ2 x (hsub x hx)
    rw [(T2.st.ro x hj).1, ← (S.ro x hj).1]
  obtain ⟨⟨kp, e1, hk⟩, e2, vp, hvp, hvf, hvl, hvj⟩ := entry_ev (lc := lc.upd 7 (.ptr ab (24 * i)))
    (j := 7) T2.st rfl (hmaj T2.st) hlst2 (fun x hx => hJ2 x (hsub x hx)) hg hsm.1 hft hsm.2
  obtain ⟨m3, x3, A3, c3, _, T3, _⟩ := ctx_str_call (lc := lc.upd 7 (.ptr ab (24 * i))) T2.st
    (O2.sub (qo' := o' + i * 96 + 0) (by omega) (by omega)) hsm.1
    (EvArgs.cons (EvE.var (i := 0) hl8.h0) (EvArgs.cons e1 (EvArgs.cons e2
      (EvArgs.cons (O2.ev_field (hix O2) (by omega)) EvArgs.nil)))) hk
  have O3 := O2.next T3
  have T23 : w.To m A c m3 A3 c3 (Reg b' (o' + i * 96) 96) := T2.trans T3 fun x i _ _ h =>
    ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩
  obtain ⟨n, hn⟩ := hopt.skip
  have hopt := EvE.un (op := .lnot) (t := IntTy.i32) (opt_ev (lc := lc.upd 7 (.ptr ab (24 * i))) T3.st hl8.h0
    (a := 16) (b := 204) hn (by omega)) (by simp only [evalUn, truthy_i32]; rfl)
  cases hb : (!decide (n ≠ 0)) with
  | false =>
    rw [hb] at hopt
    exact ⟨_, m3, A3, c3, ExS.seq (ExS.set he) (ExS.seq x2 (ExS.seq x3
      (ExS.ite (bc := false) hopt rfl ExS.skip))), hl8, T23⟩
  | true =>
    rw [hb] at hopt
    obtain ⟨m4, A4, c4, x4, T4⟩ := json_to_value_quiet _ (Nat.le_refl _) (v := es[i].2)
      (lc := lc.upd 7 (.ptr ab (24 * i))) T3.st (O3.sub (qo' := o' + i * 96 + 16) (by omega) (by omega)) hvj
      (args := [.var 0, .load .ptr (.field (.var 7) 16), .field (.index (.var 5) (.var 4) 96) 16])
      (EvArgs.cons (EvE.var hl8.h0) (EvArgs.cons
        (vfree_evLoadPtrAt (evFieldVar (o := 16) rfl (hmaj T3.st) (by omega)) (hmaj T3.st) hvf hvp)
        (EvArgs.cons (O3.ev_field (hix O3) (by omega)) EvArgs.nil)))
    exact ⟨_, m4, A4, c4, ExS.seq (ExS.set he) (ExS.seq x2 (ExS.seq x3
      (ExS.ite (bc := true) hopt rfl x4))), hl8,
      T23.trans T4 fun x i _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩⟩

theorem QCall.quiet {m : Mem} {A : Arena} {c : Block} {lc : Locals} {st : Stmt} {q qo d k N : Nat}
    (h : w.QCall m A c lc st q (qo + d) k) (hd : d + k ≤ N) : w.Quiet m A c lc st q qo N := by
  obtain ⟨m', A', c', hx, T⟩ := h
  exact ⟨_, _, _, A', c', hx, Or.inl rfl,
    T.mono fun x i _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩⟩

/-- `Quiet`, never leaving the function and preserving the locals below `j`. -/
def QuietN (w : World) (j : Nat) (m : Mem) (A : Arena) (c : Block) (lc : Locals) (st : Stmt) (q qo n : Nat) : Prop :=
  ∃ lc' m' A' c', ExS Gen.prog ⟨lc, m, false⟩ st .normal ⟨lc', m', false⟩ ∧ (∀ i, i < j → lc' i = lc i) ∧
    w.To m A c m' A' c' (Reg q qo n)

theorem QuietN.seq {j : Nat} {m : Mem} {A : Arena} {c : Block} {lc : Locals} {a b : Stmt} {q qo N : Nat}
    (h1 : w.QuietN j m A c lc a q qo N)
    (h2 : ∀ lc' m' A' c', (∀ i, i < j → lc' i = lc i) → w.To m A c m' A' c' (Reg q qo N) →
      w.QuietN j m' A' c' lc' b q qo N) : w.QuietN j m A c lc (.seq a b) q qo N := by
  obtain ⟨l1, m1, A1, c1, x1, e1, T1⟩ := h1
  obtain ⟨l2, m2, A2, c2, x2, e2, T2⟩ := h2 _ _ _ _ e1 T1
  exact ⟨l2, m2, A2, c2, ExS.seq x1 x2, fun i hi => (e2 i hi).trans (e1 i hi), T1.trans T2 fun _ _ _ _ h => h⟩

theorem QuietN.ite {j : Nat} {m : Mem} {A : Arena} {c : Block} {lc : Locals} {q qo N : Nat} {e : Expr} {v : Val}
    {x : Bool} {a b : Stmt} (he : EvE Gen.prog ⟨lc, m, false⟩ e v) (hv : truthy v = .ok x)
    (h1 : x = true → w.QuietN j m A c lc a q qo N) (h2 : x = false → w.QuietN j m A c lc b q qo N) :
    w.QuietN j m A c lc (.ite e a b) q qo N := by
  cases x with
  | true =>
    obtain ⟨lc', m', A', c', hx, h⟩ := h1 rfl
    exact ⟨lc', m', A', c', ExS.ite (bc := true) he hv hx, h⟩
  | false =>
    obtain ⟨lc', m', A', c', hx, h⟩ := h2 rfl
    exact ⟨lc', m', A', c', ExS.ite (bc := false) he hv hx, h⟩

theorem QuietN.skip {j : Nat} {m : Mem} {A : Arena} {c : Block} {lc : Locals} {q qo N : Nat} (S : w.St m A c) :
    w.QuietN j m A c lc .skip q qo N := ⟨_, _, A, c, ExS.skip, fun _ _ => rfl, S.refl _⟩

theorem QCall.quietN {j : Nat} {m : Mem} {A : Arena} {c : Block} {lc : Locals} {st : Stmt} {q qo d k N : Nat}
    (h : w.QCall m A c lc st q (qo + d) k) (hd : d + k ≤ N) : w.QuietN j m A c lc st q qo N := by
  obtain ⟨m', A', c', hx, T⟩ := h
  exact ⟨_, _, A', c', hx, fun _ _ => rfl,
    T.mono fun x i _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩⟩

/-- Strings in the read-only literals. -/
theorem lit_key (hl : w.St m A c) {k : Nat} {key : Bytes} (hb : k + key.length < Gen.literals.length)
    (hk : (Gen.literals.drop k).take (key.length + 1) = key ++ [0]) (h0 : 0 ∉ key) (hne : key ≠ [])
    (hlen : key.length < 18446744073709551616) : w.Key (.ptr 4096 k) key := by
  exact ⟨⟨4096, k, Gen.literals, rfl, hl.lit, hk, h0⟩, fun b o h => by cases h; exact hl.litJ, hne, hlen⟩

/-- A missing or present member as a pointer. -/
theorem jv_truthy {p : Val} {ov : Option Value} (h : w.JV p ov) : truthy p = .ok ov.isSome := by
  cases ov with
  | none => rw [show p = .null from h.val]; rfl
  | some v => obtain ⟨b, o, _, rfl, _⟩ := h.val; rfl

theorem get_ev {m : Mem} {A : Arena} {c : Block} {lc : Locals} {j : Nat} {p k : Val} {ov : Value} {key : Bytes}
    (S : w.St m A c) (hj : lc j = some p) (hp : w.JV p (some ov)) (hk : w.Key k key) :
    ∃ r, EvE Gen.prog ⟨lc, m, false⟩ (.call 126 [.var j, .const k]) r ∧ w.JV r (get? ov key) := by
  obtain ⟨r, h1, h2⟩ := json_get_in_ev (s := ⟨lc, m, false⟩) (EvE.var hj) (EvE.const k) (hp.at S) (hk.at S)
    hk.ne hk.len
  exact ⟨r, h1, JV.of S h2 (fun v hv => (hp.fits ov rfl).get? hv) (fun v hv => (hp.small ov rfl).get? hv)⟩

/-- `tg3__parse_extras_and_extensions` -/
theorem extras_call (hopt : w.Opts) {ov : Value} {m : Mem} {A : Arena} {c : Block}
    {q qo : Nat} {p : Val} {lc : Locals} {args : List Expr} (S : w.St m A c) (O : w.Out m A q qo 72)
    (hp : w.JV p (some ov)) (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0, p, .ptr q qo]) :
    w.QCall m A c lc (.call none 147 args) q qo 72 := by
  refine Quiet.call (fn := Gen.tg3__parse_extras_and_extensions) ha rfl rfl ?_
  generalize hlc : frameLocals [0, 1, 2] [.ptr w.cb 0, p, .ptr q qo] = l
  have h0 : l 0 = some (.ptr w.cb 0) := by rw [← hlc]; rfl
  have h1 : l 1 = some p := by rw [← hlc]; rfl
  have h2 : l 2 = some (.ptr q qo) := by rw [← hlc]; rfl
  show w.Quiet m A c (frameLocals [0, 1, 2] _) _ q qo 72
  rw [hlc]
  clear hlc ha
  obtain ⟨r1, e1, j1⟩ := get_ev (lc := l) (key := str "extras") S h1 hp
    (lit_key S (k := 4283) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine Quiet.seq (ExS.set (i := 3) e1) (S.refl _) ?_
  obtain ⟨r2, e2, j2⟩ := get_ev (lc := l.upd 3 r1) (j := 1) (key := str "extensions") S h1 hp
    (lit_key S (k := 4290) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine Quiet.seq (ExS.set (i := 4) e2) (S.refl _) ?_
  obtain ⟨r3, e3, j3⟩ := get_ev (lc := (l.upd 3 r1).upd 4 r2) (j := 1) (key := str "id") S h1 hp
    (lit_key S (k := 4301) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine Quiet.seq (ExS.set (i := 5) e3) (S.refl _) ?_
  generalize hl5 : ((l.upd 3 r1).upd 4 r2).upd 5 r3 = l5
  have a0 : l5 0 = some (.ptr w.cb 0) := by rw [← hl5]; exact h0
  have a2 : l5 2 = some (.ptr q qo) := by rw [← hl5]; exact h2
  have a3 : l5 3 = some r1 := by rw [← hl5]; rfl
  have a4 : l5 4 = some r2 := by rw [← hl5]; rfl
  have a5 : l5 5 = some r3 := by rw [← hl5]; rfl
  obtain ⟨m1, A1, c1, x1, T1, _⟩ := zero_call (lc := l5) (args := [.var 2, .const (.int IntTy.u64 72)]) S O
    (by omega) (EvArgs.cons (EvE.var a2) (EvArgs.cons (EvE.const _) EvArgs.nil))
  refine Quiet.seq x1 T1 ?_
  suffices h : w.QuietN 6 m1 A1 c1 l5 _ q qo 72 by
    obtain ⟨lc', m', A', c', hx, _, T⟩ := h
    exact ⟨_, lc', m', A', c', hx, Or.inl rfl, T⟩
  have S1 := T1.st
  have O1 := O.next T1
  have noOrig := fun {m A c lc} (S : w.St m A c) (h0 : lc 0 = some (.ptr w.cb 0)) =>
    opt_ev (lc := lc) S h0 (a := 16) (b := 200) (v := 0) hopt.noOrig (by omega)
  obtain ⟨n, hn⟩ := hopt.skip
  generalize get? ov (str "extras") = ox at j1
  generalize get? ov (str "extensions") = oe at j2
  generalize get? ov (str "id") = oi at j3
  -- never taken: `store_original_json` is off
  have orig := fun {m A c lc} {st : Stmt} (S : w.St m A c) (h0 : lc 0 = some (.ptr w.cb 0)) =>
    QuietN.ite (w := w) (j := 6) (q := q) (qo := qo) (N := 72) (a := st) (b := .skip) (noOrig (lc := lc) S h0)
      (truthy_i32 0) (fun h => absurd h (by decide)) (fun _ => QuietN.skip S)
  refine QuietN.seq ?_ fun l6 m2 A2 c2 el T2 => ?_
  · refine QuietN.ite (EvE.var a3) (jv_truthy j1) (fun hsome => ?_) fun _ => QuietN.skip S1
    obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.1 hsome
    refine QuietN.seq ?_ fun l6 m2 A2 c2 el T2 => orig T2.st (by rw [el 0 (by omega)]; exact a0)
    refine QuietN.ite (EvE.un (op := .lnot) (t := IntTy.i32) (opt_ev S1 a0 (a := 16) (b := 204) hn (by omega))
      (by simp only [evalUn, truthy_i32]; rfl)) (truthy_boolVal _) (fun _ => ?_) fun _ => QuietN.skip S1
    obtain ⟨r, m2, A2, c2, x2, T2, hr⟩ := alloc_call (lc := l5) (d := 6) (path := .ptr 4096 4283) (n := 80)
      (args := [.var 0, .const (.int IntTy.u64 80), .const (.ptr 4096 4283)]) S1 (by omega) (by omega)
      (EvArgs.cons (EvE.var a0) (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) EvArgs.nil)))
    have b0 : (l5.upd 6 (resVal r)) 0 = some (.ptr w.cb 0) := a0
    have keep : ∀ i, i < 6 → (l5.upd 6 (resVal r)) i = l5 i := fun i hi => by
      simp only [Locals.upd]; rw [if_neg (by omega)]
    rcases hr with ⟨rfl, he, _⟩ | ⟨b, o, rfl, rfl, OB, hb32, ho32, hnew⟩
    · exact ⟨_, m2, A2, c2, ExS.seq x2 (ExS.ite (bc := false) (EvE.var rfl) rfl ExS.skip), keep, T2.ofNil⟩
    obtain ⟨m3, A3, c3, x3, T3⟩ := json_to_value_quiet _ (Nat.le_refl _) (v := v)
      (lc := l5.upd 6 (.ptr b o)) T2.st OB j1 (args := [.var 0, .var 3, .var 6])
      (EvArgs.cons (EvE.var b0) (EvArgs.cons (EvE.var a3) (EvArgs.cons (EvE.var rfl) EvArgs.nil)))
    have T23 : w.To m1 A1 _ m3 A3 c3 Nil := T2.trans T3 fun x i hx ho h => by
      obtain ⟨rfl, h1, h2⟩ := h
      exact hnew i h1 h2 ho
    have O3 := O1.next T23
    obtain ⟨m4, x4, T4, _⟩ := store_p (lc := l5.upd 6 (.ptr b o)) (v := .ptr b o) (vE := .var 6) T3.st
      (O3.sub (qo' := qo + 0) (by omega) (by omega)) (O3.ev_field (EvE.var (i := 2) a2) (by omega)) (EvE.var rfl)
    exact ⟨_, m4, A3, c3, ExS.seq x2 (ExS.ite (bc := true) (EvE.var rfl) rfl (ExS.seq x3 x4)), keep,
      (T23.ofNil (R := Reg q qo 72)).trans T4 fun x i _ _ h =>
        ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩⟩
  have S2 := T2.st
  have O2 := O1.next T2
  have b0 : l6 0 = some (.ptr w.cb 0) := by rw [el 0 (by omega)]; exact a0
  have b2 : l6 2 = some (.ptr q qo) := by rw [el 2 (by omega)]; exact a2
  have b4 : l6 4 = some r2 := by rw [el 4 (by omega)]; exact a4
  have b5 : l6 5 = some r3 := by rw [el 5 (by omega)]; exact a5
  refine QuietN.seq ?_ fun l7 m3 A3 c3 el3 T3 => ?_
  · refine QuietN.ite (is_object_ev (s := ⟨l6, m2, false⟩) (a := .var 4) (EvE.var b4) (j2.at S2).at)
      (truthy_boolVal _) (fun hob => ?_) fun _ => QuietN.skip S2
    obtain ⟨es, rfl⟩ : ∃ es, oe = some (.object es) := by
      cases oe with
      | none => simp at hob
      | some v => cases v <;> simp [isObjV] at hob; exact ⟨_, rfl⟩
    refine QuietN.seq (QCall.quietN (d := 0) (extensions_quiet hopt (lc := l6) S2 O2 j2
      (args := [.var 0, .var 4, .var 2]) (EvArgs.cons (EvE.var b0) (EvArgs.cons (EvE.var b4)
        (EvArgs.cons (EvE.var b2) EvArgs.nil)))) (by omega)) fun l7 m3 A3 c3 el3 T3 =>
          orig T3.st (by rw [el3 0 (by omega)]; exact b0)
  have S3 := T3.st
  have O3 := O2.next T3
  have d0 : l7 0 = some (.ptr w.cb 0) := by rw [el3 0 (by omega)]; exact b0
  have d2 : l7 2 = some (.ptr q qo) := by rw [el3 2 (by omega)]; exact b2
  have d5 : l7 5 = some r3 := by rw [el3 5 (by omega)]; exact b5
  cases oi with
  | none =>
    obtain rfl : r3 = .null := j3.val
    exact ⟨l7, m3, A3, c3, ExS.ite (bc := false) (EvE.land_false (EvE.var d5) rfl) rfl ExS.skip,
      fun _ _ => rfl, S3.refl _⟩
  | some v =>
    obtain ⟨b, o, ids, rfl, hval, _⟩ := j3.at S3
    refine QuietN.ite (EvE.land_true (EvE.var d5) rfl (typeEqJ_ev d5 hval 4 (by omega)) (truthy_boolVal _))
      (truthy_boolVal _) (fun h4 => ?_) fun _ => QuietN.skip S3
    have h4 := type_pos h4
    cases v with
    | string s =>
      obtain ⟨⟨sp, f1, hs⟩, f2⟩ := str_payload (lc := l7) (j := 5) S3 d5 j3
      obtain ⟨m4, x4, A4, c4, _, T4, _⟩ := ctx_str_call (lc := l7) S3
        (O3.sub (qo' := qo + 56) (by omega) (by omega)) (j3.small _ rfl).str
        (EvArgs.cons (EvE.var (i := 0) d0) (EvArgs.cons f1 (EvArgs.cons f2
          (EvArgs.cons (O3.ev_field (EvE.var d2) (by omega)) EvArgs.nil)))) hs
      exact QCall.quietN (d := 56) (k := 16) ⟨m4, A4, c4, x4, T4⟩ (by omega)
    | _ => simp [valTypeCode] at h4

end World
end GlTF.C.Proofs
