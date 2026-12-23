/-
  T5: arrays of objects. `Goal.fill` is the common part of the parsers that
  allocate an array and fill it in a loop.
-/
import GlTF.C.Proofs.T5Fixed

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace World
variable {w : World} {m m' : Mem} {A A' : Arena} {c c' : Block} {q qo N : Nat} {lc : Locals}

theorem To.any {R : Nat → Nat → Prop} (T : w.To m A c m' A' c' Nil) : w.To m A c m' A' c' R :=
  T.mono fun _ _ _ _ h => h.elim

theorem Goal.fillP {α : Type} {C : Nat → Nat → α → Mem → Prop} {Post : Outcome → State → Prop}
    {vn vok vb vi sz n : Nat} {kE pE : Expr} {kv pv : Val} {r1 r2 : Option Expr} {body rest : Stmt} {P : Nat → α → Prop}
    {L M : Nat → Nat → Nat → Nat → Locals → Prop}
    (S : w.St m A c) (hn0 : 0 < n) (hn64 : n < 18446744073709551616) (hsz : 0 < sz)
    (h0 : lc 0 = some (.ptr w.cb 0)) (hn : lc vn = some (.int IntTy.u64 n))
    (hk : EvE Gen.prog ⟨lc, m, false⟩ kE kv)
    (hp : ∀ m, EvE Gen.prog ⟨lc.upd vok (boolVal true), m, false⟩ pE pv)
    (ne : 0 ≠ vok ∧ vn ≠ vok ∧ vn ≠ vb ∧ vb ≠ vi)
    (hi : ∀ b o i k lc, L b o i k lc → lc vi = some (.int IntTy.u64 i))
    (hv : ∀ b o i k lc, L b o i k lc → lc vn = some (.int IntTy.u64 n))
    (hi' : ∀ b o i k lc, M b o i k lc → lc vi = some (.int IntTy.u64 i))
    (hstep : ∀ b o i k lc, M b o i k lc → L b o (i + 1) k (lc.upd vi (.int IntTy.u64 (i + 1))))
    (hL : ∀ b o, L b o 0 0 (((lc.upd vok (boolVal true)).upd vb (.ptr b o)).upd vi (.int IntTy.u64 0)))
    (hbody : ∀ b o i k lc m A c, i < n → n < 4294967296 → k ≤ i → L b o i k lc → w.St m A c → w.Out m A b (o + k * sz) sz →
      ∃ out lc' m', ExS Gen.prog ⟨lc, m, false⟩ body out ⟨lc', m', false⟩ ∧
        IterP w C b (o + k * sz) sz (M b o i) k (P i) m A c none out lc' m')
    (fail : ∀ lc' m' A' c', w.To m A c m' A' c' Nil → hasErr c' →
      Wp (fun o s => (∃ r, o = .ret r) ∧ Post o s) lc' m' (.ret r1) ∧
      Wp (fun o s => (∃ r, o = .ret r) ∧ Post o s) lc' m' (.ret r2))
    (ok : ∀ b o lc' m' A' c' items, w.To m A c m' A' c' Nil → b < 4294967295 → n < 4294967296 → o + n * sz < 4294967296 →
      items.length ≤ n → L b o n items.length lc' → Holds w.ap w.cb m' A' (Old m A) (Elems sz C b o items) →
      (¬ hasErr c' → items.length = n ∧ ∀ i, i < n → ∃ x, items[i]? = some x ∧ P i x) → Wp Post lc' m' rest) :
    Wp Post lc m (.seq (.call (some vok) 136 [.var 0, .var vn, .const (.int IntTy.u64 sz), kE])
      (.seq (.ite (.un .lnot IntTy.i32 (.var vok)) (.ret r1) .skip)
        (.seq (.call (some vb) 133 [.var 0, .bin .mul (some IntTy.u64) (.var vn) (.const (.int IntTy.u64 sz)), pE])
          (.seq (.ite (.un .lnot IntTy.i32 (.var vb)) (.ret r2) .skip)
            (.seq (.seq (.set vi (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (forS vi vn body)) rest))))) := by
  obtain ⟨n1, n2, n3, n4⟩ := ne
  obtain ⟨m1, c1, bb, x1, T1, hb⟩ := count_call (d := vok) (path := kv) (n := n) (sz := sz) S hsz
    (EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var hn) (EvArgs.cons (EvE.const _) (EvArgs.cons hk EvArgs.nil))))
  refine Goal.seq x1 ?_
  have g1 := ev_lnot (EvE.var (p := Gen.prog) (s := ⟨lc.upd vok (boolVal bb), m1, false⟩) (i := vok)
    (v := boolVal bb) (by simp [Locals.upd]))
  rcases hb with ⟨rfl, hn32, hmul⟩ | ⟨rfl, he⟩
  rotate_left
  · exact Goal.guard g1 (truthy_boolVal _) (fun _ => (fail _ _ _ _ T1 he).1) fun h => by simp at h
  refine Goal.guard g1 (truthy_boolVal _) (fun h => by simp at h) fun _ => ?_
  have a0 : (lc.upd vok (boolVal true)) 0 = some (.ptr w.cb 0) := by simp [Locals.upd, n1, h0]
  have an : (lc.upd vok (boolVal true)) vn = some (.int IntTy.u64 n) := by simp [Locals.upd, n2, hn]
  obtain ⟨r, m2, A2, c2, x2, T2, hr⟩ := alloc_call (d := vb) (path := pv) (n := n * sz)
    (lc := lc.upd vok (boolVal true))
    (args := [.var 0, .bin .mul (some IntTy.u64) (.var vn) (.const (.int IntTy.u64 sz)), pE])
    T1.st hmul (Nat.ne_of_gt (Nat.mul_pos hn0 hsz))
    (EvArgs.cons (EvE.var a0) (EvArgs.cons (ev_mulU64 (EvE.var an) (EvE.const _) hmul) (EvArgs.cons (hp _) EvArgs.nil)))
  have T12 : w.To m A c m2 A2 c2 Nil := T1.trans T2 fun _ _ _ _ h => h
  refine Goal.seq x2 ?_
  rcases hr with ⟨rfl, he, _⟩ | ⟨b, o, rfl, rfl, OB, hb32, ho32, hnew⟩
  · have g2 := evLnotNull (EvE.var (p := Gen.prog)
      (s := ⟨(lc.upd vok (boolVal true)).upd vb (resVal none), m2, false⟩) (i := vb) (by simp [Locals.upd]; rfl))
    exact Goal.guard g2 rfl (fun _ => (fail _ _ _ _ T12 he).2) fun h => by simp at h
  have g2 : EvE Gen.prog ⟨(lc.upd vok (boolVal true)).upd vb (.ptr b o), m2, false⟩
      (.un .lnot IntTy.i32 (.var vb)) (boolVal false) := evLnotPtr (EvE.var (v := .ptr b o) (by simp [Locals.upd]))
  show Wp Post ((lc.upd vok (boolVal true)).upd vb (.ptr b o)) m2 _
  refine Goal.guard g2 rfl (fun h => by simp at h) fun _ => ?_
  have x3 := ExS.set (p := Gen.prog) (s := ⟨(lc.upd vok (boolVal true)).upd vb (.ptr b o), m2, false⟩)
    (i := vi) (EvE.cast (t := IntTy.u64) (EvE.const (.int IntTy.i32 0)) vfree_cast_u64_i32_zero)
  obtain ⟨out, l3, m3, A3, c3, x4, T3, hout⟩ := fill_loopP (w := w) (C := C) (sz := sz) (n := n)
    (b := b) (o := o) (vi := vi) (vn := vn) (r0 := none) (P := P) (body := body) (L := L b o) (M := M b o) hn64
    (hi b o) (hv b o) (hi' b o) (hstep b o) (fun i k lc m A c h1 h2 h3 h4 h5 => hbody b o i k lc m A c h1 hn32 h2 h3 h4 h5)
    T2.st OB (hL b o)
  have T123 : w.To m A c m3 A3 c3 Nil := T12.trans T3 fun x i hx ho h => by
    obtain ⟨rfl, h1, h2⟩ := h
    exact hnew i h1 h2 (T1.step.old T1.st.env.nodup hx ho)
  rcases hout with ⟨rfl, items, hle, hL', hH, hsp⟩ | ⟨⟨_, h, _⟩, _⟩
  · refine Goal.seq (ExS.seq x3 x4) (ok b o l3 m3 A3 c3 items T123 hb32 hn32 ho32 hle hL' ?_ hsp)
    exact hH.mono fun x i hx _ h => ⟨T12.step.old T12.st.env.nodup hx h, fun hr => by
      obtain ⟨rfl, h1, h2⟩ := hr
      exact hnew i h1 h2 (T1.step.old T1.st.env.nodup hx h)⟩
  · cases h

theorem Goal.fill {α : Type} {C : Nat → Nat → α → Mem → Prop} {Post : Outcome → State → Prop}
    {vn vok vb vi sz n : Nat} {kE pE : Expr} {kv pv : Val} {r1 r2 : Option Expr} {body rest : Stmt} {specs : Nat → Option α}
    {L M : Nat → Nat → Nat → Nat → Locals → Prop}
    (S : w.St m A c) (hn0 : 0 < n) (hn64 : n < 18446744073709551616) (hsz : 0 < sz)
    (h0 : lc 0 = some (.ptr w.cb 0)) (hn : lc vn = some (.int IntTy.u64 n))
    (hk : EvE Gen.prog ⟨lc, m, false⟩ kE kv)
    (hp : ∀ m, EvE Gen.prog ⟨lc.upd vok (boolVal true), m, false⟩ pE pv)
    (ne : 0 ≠ vok ∧ vn ≠ vok ∧ vn ≠ vb ∧ vb ≠ vi)
    (hi : ∀ b o i k lc, L b o i k lc → lc vi = some (.int IntTy.u64 i))
    (hv : ∀ b o i k lc, L b o i k lc → lc vn = some (.int IntTy.u64 n))
    (hi' : ∀ b o i k lc, M b o i k lc → lc vi = some (.int IntTy.u64 i))
    (hstep : ∀ b o i k lc, M b o i k lc → L b o (i + 1) k (lc.upd vi (.int IntTy.u64 (i + 1))))
    (hL : ∀ b o, L b o 0 0 (((lc.upd vok (boolVal true)).upd vb (.ptr b o)).upd vi (.int IntTy.u64 0)))
    (hbody : ∀ b o i k lc m A c, i < n → n < 4294967296 → k ≤ i → L b o i k lc → w.St m A c → w.Out m A b (o + k * sz) sz →
      ∃ out lc' m', ExS Gen.prog ⟨lc, m, false⟩ body out ⟨lc', m', false⟩ ∧
        Iter w C b (o + k * sz) sz (M b o i) k (specs i) m A c none out lc' m')
    (fail : ∀ lc' m' A' c', w.To m A c m' A' c' Nil → hasErr c' →
      Wp (fun o s => (∃ r, o = .ret r) ∧ Post o s) lc' m' (.ret r1) ∧
      Wp (fun o s => (∃ r, o = .ret r) ∧ Post o s) lc' m' (.ret r2))
    (ok : ∀ b o lc' m' A' c' items, w.To m A c m' A' c' Nil → b < 4294967295 → n < 4294967296 → o + n * sz < 4294967296 →
      items.length ≤ n → L b o n items.length lc' → Holds w.ap w.cb m' A' (Old m A) (Elems sz C b o items) →
      (¬ hasErr c' → items.length = n ∧ ∀ i, i < n → specs i = items[i]?) → Wp Post lc' m' rest) :
    Wp Post lc m (.seq (.call (some vok) 136 [.var 0, .var vn, .const (.int IntTy.u64 sz), kE])
      (.seq (.ite (.un .lnot IntTy.i32 (.var vok)) (.ret r1) .skip)
        (.seq (.call (some vb) 133 [.var 0, .bin .mul (some IntTy.u64) (.var vn) (.const (.int IntTy.u64 sz)), pE])
          (.seq (.ite (.un .lnot IntTy.i32 (.var vb)) (.ret r2) .skip)
            (.seq (.seq (.set vi (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (forS vi vn body)) rest))))) :=
  Goal.fillP (P := fun i x => specs i = some x) S hn0 hn64 hsz h0 hn hk hp ne hi hv hi' hstep hL hbody fail
    fun b o lc' m' A' c' items h1 h2 h3 h4 h5 h6 h7 h8 => ok b o lc' m' A' c' items h1 h2 h3 h4 h5 h6 h7 (specs_of h8)

/-- `*out = ptr; *count = n;` -/
theorem store_ac {n vb vk vp vq : Nat} {b o : Nat} (S : w.St m A c) (O : w.Out m A q qo 12)
    (h3 : lc vp = some (.ptr q qo)) (h4 : lc vq = some (.ptr q (qo + 8))) (hb : lc vb = some (.ptr b o))
    (hk : lc vk = some (.int IntTy.u64 n)) (hn : n < 4294967296) :
    ∃ m1 m', ExS Gen.prog ⟨lc, m, false⟩ (.store .ptr (.var vp) (.var vb)) .normal ⟨lc, m1, false⟩ ∧
      ExS Gen.prog ⟨lc, m1, false⟩ (.store (.int IntTy.u32) (.var vq) (.cast IntTy.u32 (.var vk))) .normal ⟨lc, m', false⟩ ∧
      w.To m A c m' A c (Reg q qo 12) ∧ At m' q qo (encodeLE 8 (ptrPack (.ptr b o))) ∧
      At m' q (qo + 8) (encodeLE 4 n) := by
  obtain ⟨m1, x1, T1, a1⟩ := store_p S (O.sub (Nat.le_refl _) (by omega)) (EvE.var h3) (EvE.var hb)
  have O1 := O.next T1
  obtain ⟨m2, x2, T2, a2⟩ := store_u32 T1.st (O1.sub (qo' := qo + 8) (by omega) (by omega))
    (EvE.var h4) (EvE.cast (EvE.var hk) (cast_u32_u64 hn))
  refine ⟨m1, m2, x1, x2,
    (T1.mono fun x i _ _ h => ⟨h.1, h.2.1, by have := h.2.2; omega⟩).trans T2
      fun x i _ _ h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩,
    T2.at O1 a1 (Nat.le_refl _) (by simp) fun i h1 h2 h => ?_, a2⟩
  have := h.2.1; simp at h2; omega

/-- The array as a member, once pointer and count have been stored. -/
theorem arrC_holds {α : Type} {C : Nat → Nat → α → Mem → Prop} {m1 m2 : Mem} {A1 : Arena} {c1 : Block} {sz b o : Nat}
    {items : List α} (O : w.Out m A q qo 12) (T1 : w.To m A c m1 A1 c1 Nil) (T2 : w.To m1 A1 c1 m2 A1 c1 (Reg q qo 12))
    (hb : b < 4294967295) (hl : items.length < 4294967296) (ho : o + items.length * sz < 4294967296)
    (hH : Holds w.ap w.cb m1 A1 (Old m A) (Elems sz C b o items))
    (a1 : At m2 q qo (encodeLE 8 (ptrPack (.ptr b o)))) (a2 : At m2 q (qo + 8) (encodeLE 4 items.length)) :
    Holds w.ap w.cb m2 A1 (Rest m A q qo 12) (ArrC sz C q qo items) := by
  have TT := (T1.any (R := Reg q qo 12)).trans T2 fun _ _ _ _ h => h
  have g := (hH.step T2.step (fun x i hx _ h => by
    obtain ⟨rfl, h1, h2⟩ := h; exact O.old h1 h2) T2.st.env.nodup).mono (W' := Rest m A q qo 12) fun x i _ _ h => h.1
  exact (g.and ((O.holds TT a1 (Nat.le_refl _) (by simp)).and (O.holds TT a2 (by omega) (by simp)))).imp
    fun _ h => ⟨h.2.2, hl, Or.inr ⟨b, o, hb, ho, h.2.1, h.1⟩⟩

/-! ### `DEFINE_PARSE_ITEMS`: the elements of a nested array -/

def itemsF (f sz : Nat) : Func where
  params := [0, 1, 2, 3, 4, 5]
  body := .seq (.set 6 (.call 126 [.var 1, .var 2]))
    (.seq (.ite (.un .lnot IntTy.i32 (.call 121 [.var 6])) (.ret none) .skip)
      (.seq (.call (some 7) 122 [.var 6])
        (.seq (.ite (.bin .eq (some IntTy.u64) (.var 7) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (.ret none) .skip)
          (.seq (.call (some 10) 136 [.var 0, .var 7, .const (.int IntTy.u64 sz), .var 2])
            (.seq (.ite (.un .lnot IntTy.i32 (.var 10)) (.ret none) .skip)
              (.seq (.call (some 9) 133 [.var 0, .bin .mul (some IntTy.u64) (.var 7) (.const (.int IntTy.u64 sz)), .var 5])
                (.seq (.ite (.un .lnot IntTy.i32 (.var 9)) (.ret none) .skip)
                  (.seq (.seq (.set 8 (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
                      (forS 8 7 (.call none f [.var 0, .call 123 [.var 6, .var 8], .index (.var 9) (.var 8) sz])))
                    (.seq (.store .ptr (.var 3) (.var 9))
                      (.store (.int IntTy.u32) (.var 4) (.cast IntTy.u32 (.var 7))))))))))))

structure ILoc (w : World) (q qo n b o : Nat) (it : Val) (i : Nat) (lc : Locals) : Prop where
  h0 : lc 0 = some (.ptr w.cb 0)
  h3 : lc 3 = some (.ptr q qo)
  h4 : lc 4 = some (.ptr q (qo + 8))
  h6 : lc 6 = some it
  h7 : lc 7 = some (.int IntTy.u64 n)
  h8 : lc 8 = some (.int IntTy.u64 i)
  h9 : lc 9 = some (.ptr b o)

theorem arr_eq {ov : Value} {key : String} :
    (∃ vs, get? ov (str key) = some (.array vs) ∧ arr ov key = vs ∧ (get? ov (str key)).any isArrV = true) ∨
    (arr ov key = [] ∧ (get? ov (str key)).any isArrV = false) := by
  unfold arr
  cases hg : get? ov (str key) with
  | none => exact Or.inr ⟨rfl, rfl⟩
  | some v => cases v <;> first | exact Or.inr ⟨rfl, rfl⟩ | exact Or.inl ⟨_, rfl, rfl, rfl⟩

/-- The template fills an array with what the element parser `f` gives. -/
theorem items_call {α : Type} {f F sz : Nat} {C : Nat → Nat → α → Mem → Prop} {el : Value → Option α}
    (hF : Gen.prog F = some (itemsF f sz)) (hsz : 0 < sz) (hel : w.ObjOk f sz C el)
    {args : List Expr} {op kp par : Val} {ov : Value} {key : String} (S : w.St m A c) (O : w.Out m A q qo 12)
    (hz : ArrZ q qo m)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0, op, kp, .ptr q qo, .ptr q (qo + 8), par])
    (hv : w.JV op (some ov)) (hk : w.Key kp (str key)) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none F args) .normal ⟨lc, m', false⟩ ∧
      w.Res m A c m' q qo 12 (ArrC sz C) ((arr ov key).mapM el) := by
  refine Goal.call ha hF rfl ?_
  show Wp _ (frameLocals [0, 1, 2, 3, 4, 5] _) m _
  refine get_var (jo := 1) (jk := 2) S rfl rfl hv hk fun p hp => ?_
  generalize hl0 : (frameLocals [0, 1, 2, 3, 4, 5] [.ptr w.cb 0, op, kp, .ptr q qo, .ptr q (qo + 8), par]).upd 6 p = l0
  have b0 : l0 0 = some (.ptr w.cb 0) := by rw [← hl0]; rfl
  have b2 : l0 2 = some kp := by rw [← hl0]; rfl
  have b3 : l0 3 = some (.ptr q qo) := by rw [← hl0]; rfl
  have b4 : l0 4 = some (.ptr q (qo + 8)) := by rw [← hl0]; rfl
  have b5 : l0 5 = some par := by rw [← hl0]; rfl
  have b6 : l0 6 = some p := by rw [← hl0]; rfl
  have harr := ev_lnot (is_array_ev (s := ⟨l0, m, false⟩) (a := .var 6) (EvE.var b6) (hp.at S).at)
  have fin : ∀ {l' m' A' c'}, w.To m A c m' A' c' Nil → (¬ hasErr c' → (arr ov key).mapM el = some []) →
      Wp (fun o s => (∃ r, o = .ret r) ∧ w.Fin m A c q qo 12 (ArrC sz C) ((arr ov key).mapM el) o s) l' m' (.ret none) :=
    fun T h => ⟨_, _, ExS.ret_none, ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, _, _, [], T.any, arrZ_holds O T (hz.keep O T), h⟩
  refine Goal.guard harr (truthy_boolVal _) (fun h => fin (S.refl _) fun _ => ?_) fun h => ?_
  · rcases arr_eq (ov := ov) (key := key) with ⟨vs, _, _, h'⟩ | ⟨h', _⟩
    · rw [h'] at h; simp at h
    · rw [h']; rfl
  obtain ⟨vs, hg, harr', -⟩ : ∃ vs, get? ov (str key) = some (.array vs) ∧ arr ov key = vs ∧ True := by
    rcases arr_eq (ov := ov) (key := key) with ⟨vs, h1, h2, _⟩ | ⟨_, h'⟩
    · exact ⟨vs, h1, h2, trivial⟩
    · rw [h'] at h; simp at h
  rw [hg] at hp
  have hlen := jv_len hp
  obtain ⟨l1, hs⟩ := array_size_exs (ro := false) (hp.at S).at
  simp only [Option.map_some, Option.getD_some, arrItems] at hs
  refine Goal.seq (ExS.call_dst (fn := Gen.tg3json_array_size) (EvArgs.cons (EvE.var b6) EvArgs.nil) rfl rfl hs) ?_
  have e0 := evEqU64 (s := ⟨l0.upd 7 (.int IntTy.u64 vs.length), m, false⟩) (a := .var 7) (EvE.var rfl)
    (EvE.cast (t := IntTy.u64) (EvE.const (.int IntTy.i32 0)) vfree_cast_u64_i32_zero) hlen (by decide)
  refine Goal.guard e0 (truthy_boolVal _) (fun h => fin (S.refl _) fun _ => ?_) fun h => ?_
  · have : vs = [] := List.length_eq_zero_iff.1 (by simpa using h)
    rw [harr', this]; rfl
  have hpos : 0 < vs.length := by simp at h; exact List.length_pos_iff.2 h
  refine Goal.fill (w := w) (C := C) (vn := 7) (vok := 10) (vb := 9) (vi := 8) (n := vs.length) (kv := kp) (pv := par)
    (specs := fun i => vs[i]?.bind el)
    (L := fun b o i k lc => k = i ∧ w.ILoc q qo vs.length b o p i lc)
    (M := fun b o i k lc => k = i + 1 ∧ w.ILoc q qo vs.length b o p i lc)
    S hpos hlen hsz b0 rfl (EvE.var b2) (fun _ => EvE.var b5) (by decide)
    (fun _ _ _ _ _ h => h.2.h8) (fun _ _ _ _ _ h => h.2.h7) (fun _ _ _ _ _ h => h.2.h8)
    (fun b o i k lc h => ⟨h.1, by obtain ⟨_, h0, h3, h4, h6, h7, h8, h9⟩ := h; constructor <;> first | rfl | assumption⟩)
    (fun b o => ⟨rfl, b0, b3, b4, b6, rfl, rfl, rfl⟩) ?_
    (fun l' m' A' c' T he => ⟨fin T fun h => absurd he h, fin T fun h => absurd he h⟩) ?_
  · rintro b o i k lc m A c hi _ _ ⟨rfl, hl⟩ S O
    obtain ⟨r, h1, h2⟩ := array_get_in_ev (s := ⟨lc, m, false⟩) (EvE.var hl.h6) (EvE.var hl.h8) (by omega) (hp.at S)
    have hgi : vs[k]? = some vs[k] := List.getElem?_eq_getElem hi
    simp only [Option.map_some, Option.getD_some, arrItems, hgi] at h2
    obtain ⟨m', hx, hr⟩ := hel S O (JV.of S h2 (fun u hu => by cases hu; exact (hp.fits _ rfl).elem hgi)
      (fun u hu => by cases hu; exact (hp.small _ rfl).elem hgi))
      (EvArgs.cons (EvE.var hl.h0) (EvArgs.cons h1 (EvArgs.cons (ev_index O hl.h9 hl.h8) EvArgs.nil)))
    exact ⟨_, _, m', hx, Or.inl ⟨Or.inl rfl, ⟨rfl, hl⟩, by simpa [hgi] using hr⟩⟩
  · rintro b o l' m' A' c' items T hb hn ho hle ⟨hk', hl⟩ hH hsp
    obtain ⟨m1, m2, x1, x2, T2, a1, a2⟩ := store_ac (vb := 9) (vk := 7) (vp := 3) (vq := 4) (n := vs.length) T.st (O.next T)
      hl.h3 hl.h4 hl.h9 hl.h7 hn
    refine Goal.seq x1 ⟨_, _, x2, Or.inl rfl, A', c', items, T.any.trans T2 fun _ _ _ _ h => h,
      arrC_holds O T T2 hb (by omega) (by rw [hk']; exact ho) hH a1 (by rw [hk']; exact a2), fun he => ?_⟩
    obtain ⟨h1, h2⟩ := hsp he
    rw [harr']; exact mapM_of_get h1 h2

/-! ### `DEFINE_PARSE_SECTION`: a top-level array -/

def secBody (f sz : Nat) (args : List Expr) : Stmt :=
  .seq (.set 11 (.call 123 [.var 5, .var 7]))
    (.seq (.ite (.un .lnot IntTy.i32 (.call 120 [.var 11]))
        (.seq (errJ [.load .ptr (.field (.var 0) 8), .load .ptr (.field (.var 0) 0), .cast IntTy.u32 (.const (.int IntTy.i32 2)),
          .cast IntTy.u32 (.const (.int IntTy.i32 11)), .var 2, .const (.ptr 4096 6235), .cast IntTy.u32 (.var 7)]) .cont) .skip)
      (.seq (.call none f (.var 0 :: .var 11 :: .index (.var 9) (.var 8) sz :: args))
        (.set 8 (.cast IntTy.u64 (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var 8)) (.const (.int IntTy.u64 1)))))))

def secF (f sz : Nat) (args : List Expr) : Func where
  params := [0, 1, 2, 3, 4]
  body := .seq (.set 5 (.call 126 [.var 1, .var 2]))
    (.seq (.set 8 (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
    (.seq (.ite (.un .lnot IntTy.i32 (.call 121 [.var 5])) (.ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 0))))) .skip)
      (.seq (.call (some 6) 122 [.var 5])
        (.seq (.ite (.bin .eq (some IntTy.u64) (.var 6) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
            (.ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 0))))) .skip)
          (.seq (.call (some 10) 136 [.var 0, .var 6, .const (.int IntTy.u64 sz), .var 2])
            (.seq (.ite (.un .lnot IntTy.i32 (.var 10)) (.ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 0))))) .skip)
              (.seq (.call (some 9) 133 [.var 0, .bin .mul (some IntTy.u64) (.var 6) (.const (.int IntTy.u64 sz)), .var 2])
                (.seq (.ite (.un .lnot IntTy.i32 (.var 9)) (.ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 50))))) .skip)
                  (.seq (.seq (.set 7 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (forS 7 6 (secBody f sz args)))
                    (.seq (.store .ptr (.var 3) (.var 9))
                      (.seq (.store (.int IntTy.u32) (.var 4) (.cast IntTy.u32 (.var 8)))
                        (.ret (some (.cast IntTy.u32 (.cond (.load (.int IntTy.i32) (.field (.var 0) 288))
                          (.const (.int IntTy.i32 50)) (.const (.int IntTy.i32 0)))))))))))))))))

structure SLoc (w : World) (q qo n b o : Nat) (it kv : Val) (i k : Nat) (lc : Locals) : Prop where
  h0 : lc 0 = some (.ptr w.cb 0)
  h2 : lc 2 = some kv
  h3 : lc 3 = some (.ptr q qo)
  h4 : lc 4 = some (.ptr q (qo + 8))
  h5 : lc 5 = some it
  h6 : lc 6 = some (.int IntTy.u64 n)
  h7 : lc 7 = some (.int IntTy.u64 i)
  h8 : lc 8 = some (.int IntTy.u64 k)
  h9 : lc 9 = some (.ptr b o)

/-- Parser of the element at index `i`; `args` are its further arguments. -/
def ElOkP (w : World) {α : Type} (f N : Nat) (args : List Expr) (C : Nat → Nat → α → Mem → Prop)
    (P : Nat → Value → α → Prop) : Prop :=
  ∀ {m : Mem} {A : Arena} {c : Block} {q qo i : Nat} {lc : Locals} {op : Val} {ov : Value} {pe : Expr},
    w.St m A c → w.Out m A q qo N → w.JV op (some ov) → lc 0 = some (.ptr w.cb 0) → lc 11 = some op →
    lc 7 = some (.int IntTy.u64 i) → i < 4294967296 → EvE Gen.prog ⟨lc, m, false⟩ pe (.ptr q qo) →
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none f (.var 0 :: .var 11 :: pe :: args)) .normal ⟨lc, m', false⟩ ∧
      w.ResP m A c m' q qo N C (P i ov)

/-- Parser of the element at index `i`; `args` are its further arguments. -/
def ElOk (w : World) {α : Type} (f N : Nat) (args : List Expr) (C : Nat → Nat → α → Mem → Prop)
    (el : Nat → Value → Option α) : Prop :=
  ∀ {m : Mem} {A : Arena} {c : Block} {q qo i : Nat} {lc : Locals} {op : Val} {ov : Value} {pe : Expr},
    w.St m A c → w.Out m A q qo N → w.JV op (some ov) → lc 0 = some (.ptr w.cb 0) → lc 11 = some op →
    lc 7 = some (.int IntTy.u64 i) → i < 4294967296 → EvE Gen.prog ⟨lc, m, false⟩ pe (.ptr q qo) →
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none f (.var 0 :: .var 11 :: pe :: args)) .normal ⟨lc, m', false⟩ ∧
      w.Res m A c m' q qo N C (el i ov)

theorem ObjOk.el {α : Type} {f N : Nat} {C : Nat → Nat → α → Mem → Prop} {spec : Value → Option α}
    (h : w.ObjOk f N C spec) : w.ElOk f N [] C fun _ => spec :=
  fun S O hv h0 h11 _ _ hp => h S O hv (EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h11) (EvArgs.cons hp EvArgs.nil)))

def secEl {α : Type} (el : Nat → Value → Option α) (i : Nat) : Value → Option α
  | .object es => el i (.object es)
  | _ => none

theorem mapM_zipIdx {α : Type} {g : Value × Nat → Option α} : ∀ {vs : List Value} {items : List α} {k : Nat},
    items.length = vs.length → (∀ i, i < vs.length → (vs[i]?.bind fun v => g (v, k + i)) = items[i]?) →
    (vs.zipIdx k).mapM g = some items
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | v :: vs, x :: items, k, h, hg => by
    have h0 : g (v, k) = some x := by simpa using hg 0 (by simp)
    have ht := mapM_zipIdx (vs := vs) (items := items) (k := k + 1) (g := g) (by simpa using h)
      fun i hi => by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hg (i + 1) (by simpa using hi)
    simp [List.zipIdx_cons, List.mapM_cons, h0, ht]

/-- The result code of a section is zero unless an error is recorded. -/
def SecOkP (w : World) {α : Type} (F sz : Nat) (C : Nat → Nat → α → Mem → Prop)
    (P : Value → String → List α → Prop) : Prop :=
  ∀ {m : Mem} {A : Arena} {c : Block} {q qo d : Nat} {lc : Locals} {args : List Expr} {op kp : Val} {ov : Value}
    {key : String}, w.St m A c → w.Out m A q qo 12 → ArrZ q qo m → w.JV op (some ov) → w.Key kp (str key) →
    EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0, op, kp, .ptr q qo, .ptr q (qo + 8)] →
    ∃ r m', r < 4294967296 ∧
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) F args) .normal ⟨lc.upd d (.int IntTy.u32 r), m', false⟩ ∧
      w.ResP m A c m' q qo 12 (ArrC sz (Full sz C)) (fun x => r = 0 ∧ P ov key x)

/-- `SecOkP` for a specification that is a function. -/
def SecOk (w : World) {α : Type} (F sz : Nat) (C : Nat → Nat → α → Mem → Prop) (spec : Value → String → Option (List α)) : Prop :=
  w.SecOkP F sz C fun ov key x => spec ov key = some x

/-- Every element of the array member `key` is an object `v`, and `P i v x`
    holds for its index `i` and its result `x`. -/
def SecP {α : Type} (P : Nat → Value → α → Prop) (ov : Value) (key : String) (xs : List α) : Prop :=
  xs.length = (arr ov key).length ∧ ∀ i, i < (arr ov key).length →
    ∃ x es, xs[i]? = some x ∧ (arr ov key)[i]? = some (.object es) ∧ P i (.object es) x

theorem ctx_flag (S : w.St m A c) (h0 : lc 0 = some (.ptr w.cb 0)) {k : Nat} (hk : k + 4 ≤ 304) :
    EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.i32) (.field (.var 0) k)) (.int IntTy.i32 (flagAt c k)) := by
  have hl := S.env.ctxLen
  exact EvE.load (evFieldVar (o := k) h0 S.env.ctx (by omega)) (by
    simp only [load, readBytes, S.env.ctx, Ty.size, show IntTy.i32.bytes = 4 from rfl, Nat.zero_add,
      show k + 4 ≤ c.length by omega, if_true, Res.bind_eq, Res.bind_ok]; rfl)

theorem sectionP_ok {α : Type} {f F sz : Nat} {xa : List Expr} {C : Nat → Nat → α → Mem → Prop}
    {P : Nat → Value → α → Prop} (hF : Gen.prog F = some (secF f sz xa)) (hsz : 0 < sz) (hel : w.ElOkP f sz xa C P) :
    w.SecOkP F sz C (SecP P) := by
  intro m A c q qo d lc args op kp ov key S O hz hv hk ha
  suffices H : Wp (fun o s => ∃ r, r < 4294967296 ∧ o = .ret (some (.int IntTy.u32 r)) ∧
      w.ResP m A c s.mem q qo 12 (ArrC sz (Full sz C)) (fun x => r = 0 ∧ SecP P ov key x))
      (frameLocals [0, 1, 2, 3, 4] [.ptr w.cb 0, op, kp, .ptr q qo, .ptr q (qo + 8)]) m (secF f sz xa).body by
    obtain ⟨o, s', hx, r, hr, rfl, h⟩ := H
    exact ⟨r, s'.mem, hr, ExS.call_dst ha hF rfl hx, h⟩
  refine get_var (jo := 1) (jk := 2) S rfl rfl hv hk fun p hp => ?_
  refine Goal.seq (ExS.set (v := .int IntTy.u64 0) (EvE.cast (EvE.const _) vfree_cast_u64_i32_zero)) ?_
  generalize hl0 : ((frameLocals [0, 1, 2, 3, 4] [.ptr w.cb 0, op, kp, .ptr q qo, .ptr q (qo + 8)]).upd 5 p).upd 8
    (.int IntTy.u64 0) = l0
  have b0 : l0 0 = some (.ptr w.cb 0) := by rw [← hl0]; rfl
  have b2 : l0 2 = some kp := by rw [← hl0]; rfl
  have b3 : l0 3 = some (.ptr q qo) := by rw [← hl0]; rfl
  have b4 : l0 4 = some (.ptr q (qo + 8)) := by rw [← hl0]; rfl
  have b5 : l0 5 = some p := by rw [← hl0]; rfl
  have b8 : l0 8 = some (.int IntTy.u64 0) := by rw [← hl0]; rfl
  have harr := ev_lnot (is_array_ev (s := ⟨l0, m, false⟩) (a := .var 5) (EvE.var b5) (hp.at S).at)
  have fin : ∀ {l' m' A' c' r}, r < 2147483648 → w.To m A c m' A' c' Nil →
      (¬ hasErr c' → r = 0 ∧ SecP P ov key []) →
      Wp (fun o s => (∃ r, o = .ret r) ∧ ∃ r, r < 4294967296 ∧ o = .ret (some (.int IntTy.u32 r)) ∧
        w.ResP m A c s.mem q qo 12 (ArrC sz (Full sz C)) (fun x => r = 0 ∧ SecP P ov key x)) l' m'
        (.ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 r))))) :=
    fun hr T h => ⟨_, _, ExS.ret (EvE.cast (EvE.const _) (vfree_cast_u32_i32 _ hr)), ⟨_, rfl⟩, _, by omega, rfl, _, _, [],
      T.any, arrZ_holds O T (hz.keep O T), h⟩
  refine Goal.guard harr (truthy_boolVal _) (fun h => fin (by omega) (S.refl _) fun _ => ⟨rfl, ?_⟩) fun h => ?_
  · rcases arr_eq (ov := ov) (key := key) with ⟨vs, _, _, h'⟩ | ⟨h', _⟩
    · rw [h'] at h; simp at h
    · exact ⟨by rw [h']; rfl, fun i hi => by rw [h'] at hi; simp at hi⟩
  obtain ⟨vs, hg, harr'⟩ : ∃ vs, get? ov (str key) = some (.array vs) ∧ arr ov key = vs := by
    rcases arr_eq (ov := ov) (key := key) with ⟨vs, h1, h2, _⟩ | ⟨_, h'⟩
    · exact ⟨vs, h1, h2⟩
    · rw [h'] at h; simp at h
  rw [hg] at hp
  have hlen := jv_len hp
  obtain ⟨l1, hs⟩ := array_size_exs (ro := false) (hp.at S).at
  simp only [Option.map_some, Option.getD_some, arrItems] at hs
  refine Goal.seq (ExS.call_dst (fn := Gen.tg3json_array_size) (EvArgs.cons (EvE.var b5) EvArgs.nil) rfl rfl hs) ?_
  have e0 := evEqU64 (s := ⟨l0.upd 6 (.int IntTy.u64 vs.length), m, false⟩) (a := .var 6) (EvE.var rfl)
    (EvE.cast (t := IntTy.u64) (EvE.const (.int IntTy.i32 0)) vfree_cast_u64_i32_zero) hlen (by decide)
  refine Goal.guard e0 (truthy_boolVal _) (fun h => fin (by omega) (S.refl _) fun _ => ⟨rfl, ?_⟩) fun h => ?_
  · have : vs = [] := List.length_eq_zero_iff.1 (by simpa using h)
    exact ⟨by rw [harr', this]; rfl, fun i hi => by rw [harr', this] at hi; simp at hi⟩
  have hpos : 0 < vs.length := by simp at h; exact List.length_pos_iff.2 h
  refine Goal.fillP (w := w) (C := Full sz C) (vn := 6) (vok := 10) (vb := 9) (vi := 7) (n := vs.length) (kv := kp) (pv := kp)
    (P := fun i x => ∃ es, vs[i]? = some (.object es) ∧ P i (.object es) x)
    (L := fun b o i k lc => w.SLoc q qo vs.length b o p kp i k lc)
    (M := fun b o i k lc => w.SLoc q qo vs.length b o p kp i k lc)
    S hpos hlen hsz b0 rfl (EvE.var b2) (fun _ => EvE.var b2) (by decide)
    (fun _ _ _ _ _ h => h.h7) (fun _ _ _ _ _ h => h.h6) (fun _ _ _ _ _ h => h.h7)
    (fun b o i k lc h => by obtain ⟨h0, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h; constructor <;> first | rfl | assumption)
    (fun b o => ⟨b0, b2, b3, b4, b5, rfl, rfl, b8, rfl⟩) ?_
    (fun l' m' A' c' T he => ⟨fin (by omega) T fun h => absurd he h, fin (by omega) T fun h => absurd he h⟩) ?_
  · rintro b o i k lc m A c hi hn32 hki hl S O
    obtain ⟨r, h1, h2⟩ := array_get_in_ev (s := ⟨lc, m, false⟩) (EvE.var hl.h5) (EvE.var hl.h7) (by omega) (hp.at S)
    have hgi : vs[i]? = some vs[i] := List.getElem?_eq_getElem hi
    simp only [Option.map_some, Option.getD_some, arrItems, hgi] at h2
    have hr : w.JV r (some vs[i]) := JV.of S h2 (fun u hu => by cases hu; exact (hp.fits _ rfl).elem hgi)
      (fun u hu => by cases hu; exact (hp.small _ rfl).elem hgi)
    generalize hl' : lc.upd 11 r = l'
    have hL : w.SLoc q qo vs.length b o p kp i k l' := by
      obtain ⟨h0, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hl
      subst hl'; constructor <;> assumption
    have h11 : l' 11 = some r := by subst hl'; rfl
    have ho := ev_lnot (is_object_ev (s := ⟨l', m, false⟩) (a := .var 11) (EvE.var h11) (hr.at S).at)
    have x0 : ExS Gen.prog ⟨lc, m, false⟩ (.set 11 (.call 123 [.var 5, .var 7])) .normal ⟨l', m, false⟩ := by
      subst hl'; exact ExS.set h1
    show ∃ out lc' m', ExS _ _ (.seq _ _) _ _ ∧ _
    by_cases hob : isObjV vs[i] = true
    · obtain ⟨es, hes⟩ : ∃ es, vs[i] = .object es := by
        generalize vs[i] = v at hob; cases v <;> simp [isObjV] at hob; exact ⟨_, rfl⟩
      obtain ⟨m', hx, hres⟩ := hel S O hr hL.h0 h11 hL.h7 (by omega) (ev_index O hL.h9 hL.h8)
      have x3 := ExS.set (p := Gen.prog) (i := 8) (evIncU64Var l' m' false 8 k (by omega) hL.h8)
      refine ⟨_, _, m', ExS.seq x0 (ExS.seq (ExS.ite (bc := false) ho (by simp [hob, truthy_boolVal]) ExS.skip)
        (ExS.seq hx x3)), Or.inl ⟨Or.inl rfl, ?_, ?_⟩⟩
      · obtain ⟨h0, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hL
        constructor <;> first | rfl | assumption
      · obtain ⟨A', c', x, h1, h2, h3⟩ := hres.full O hsz
        exact ⟨A', c', x, h1, h2, fun he => ⟨es, by rw [hgi, hes], hes ▸ h3 he⟩⟩
    · obtain ⟨m', c', hx, T, he⟩ := err_step (lc := l') S hL.h0 (args := [.load .ptr (.field (.var 0) 8), .load .ptr (.field (.var 0) 0), .cast IntTy.u32 (.const (.int IntTy.i32 2)),
          .cast IntTy.u32 (.const (.int IntTy.i32 11)), .var 2, .const (.ptr 4096 6235), .cast IntTy.u32 (.var 7)]) (by
            have := hL.h0; have := hL.h2; have := hL.h7; sink_ok)
      refine ⟨_, l', m', ExS.seq x0 (ExS.seq_cont (ExS.ite (bc := true) ho (by simp [hob, truthy_boolVal]) (ExS.seq hx ExS.cont))),
        Or.inr (Or.inl ⟨Or.inr rfl, hL, _, _, T.any, he⟩)⟩
  · rintro b o l' m' A' c' items T hb hn ho hle hl hH hsp
    obtain ⟨m1, m2, x1, x2, T2, a1, a2⟩ := store_ac (vb := 9) (vk := 8) (vp := 3) (vq := 4) (n := items.length) T.st (O.next T)
      hl.h3 hl.h4 hl.h9 hl.h8 (by omega)
    refine Goal.seq x1 (Goal.seq x2 ?_)
    have hf := ctx_flag T2.st hl.h0 (k := 288) (by omega)
    have hR : Holds w.ap w.cb m2 A' (Rest m A q qo 12) (ArrC sz (Full sz C) q qo items) :=
      arrC_holds O T T2 hb (by omega) (by have := Nat.mul_le_mul_right sz hle; omega) hH a1 a2
    refine ⟨_, _, ExS.ret (EvE.cast (EvE.cond (bc := decide (flagAt c' 288 ≠ 0)) (v := .int IntTy.i32 (if flagAt c' 288 ≠ 0 then 50 else 0))
      hf (truthy_i32 _) ?_) (vfree_cast_u32_i32 _ (by split <;> omega))), _, by split <;> omega, rfl, A', c', items,
      T.any.trans T2 fun _ _ _ _ h => h, hR, fun he => ?_⟩
    · by_cases h : flagAt c' 288 = 0 <;> simp [h] <;> exact EvE.const _
    · have : flagAt c' 288 = 0 := Classical.byContradiction fun h => he (T.st.inv h)
      obtain ⟨h1, h2⟩ := hsp he
      refine ⟨by simp [this], by rw [harr']; exact h1, fun i hi => ?_⟩
      rw [harr'] at hi ⊢
      obtain ⟨x, g1, es, g2, g3⟩ := h2 i hi
      exact ⟨x, es, g1, g2, g3⟩

theorem section_ok {α : Type} {f F sz : Nat} {xa : List Expr} {C : Nat → Nat → α → Mem → Prop}
    {el : Nat → Value → Option α} (hF : Gen.prog F = some (secF f sz xa)) (hsz : 0 < sz) (hel : w.ElOk f sz xa C el) :
    w.SecOk F sz C (sectionIdx el) := by
  intro m A c q qo d lc args op kp ov key S O hz hv hk ha
  obtain ⟨r, m', hr, hx, A', c', x, T, H, hs⟩ := sectionP_ok (P := fun i v x => el i v = some x) hF hsz hel S O hz hv hk ha (d := d)
  refine ⟨r, m', hr, hx, A', c', x, T, H, fun he => ?_⟩
  obtain ⟨h0, h1, h2⟩ := hs he
  refine ⟨h0, mapM_zipIdx h1 fun i hi => ?_⟩
  obtain ⟨y, es, g1, g2, g3⟩ := h2 i hi
  rw [g1, g2]; simpa using g3

end World
end GlTF.C.Proofs
