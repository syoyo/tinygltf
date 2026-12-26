import GlTF.C.Proofs.T5Query
import GlTF.C.Proofs.T4ValueFree

/-!
# T7: Non-finite real detector over JSON value trees

`tg3__json_tree_has_nonfinite` (function id 295, from `tiny_gltf_v3.c`) walks a
`tg3json_value` tree before serialization and returns 1 iff some `TG3JSON_REAL`
leaf has an exponent field of all ones (NaN or ±Infinity), 0 otherwise. The
writer refuses such trees because JSON text cannot represent them (the
stringifier itself would emit `"null"` for non-finite reals).

The function never writes memory, so its postcondition keeps `m` unchanged and
its recursive calls appear in expression positions (`ro = true`). The pure
predicate `valNonfinite` is stated on `b64Bits x` of `Value.real x` leaves.
-/

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
open GlTF.C.Gen
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- IEEE-754 binary64 non-finite exponent test on raw bits (`0x7ff...`). -/
def b64NonfiniteBits (bits : Nat) : Bool :=
  decide (bits &&& 0x7ff0000000000000 = 0x7ff0000000000000)

mutual
def valNonfinite : Value → Bool
  | .real x => b64NonfiniteBits (b64Bits x)
  | .array vs => listNonfinite vs
  | .object es => objNonfinite es
  | _ => false
def listNonfinite : List Value → Bool
  | [] => false
  | v :: vs => valNonfinite v || listNonfinite vs
def objNonfinite : List (Bytes × Value) → Bool
  | [] => false
  | (_, v) :: es => valNonfinite v || objNonfinite es
end

theorem b64NonfiniteBits_of_fits {x : Binary64} (hx : FitsF64 x) :
    b64NonfiniteBits (b64Bits x) = decide (x.exp = 2047) := by
  have hexp : b64Bits x / 2 ^ 52 % 2 ^ 11 = x.exp := by
    obtain ⟨sg, e, m⟩ := x
    obtain ⟨he, hm⟩ := hx
    simp only at he hm
    unfold b64Bits; cases sg <;> simp <;> omega
  unfold b64NonfiniteBits
  rw [and_expMask, hexp]
  apply decide_eq_decide.mpr
  have he : x.exp < 2048 := hx.1
  omega

private theorem listRank_lt {vs : List Value} {i : Nat} (hi : i < vs.length) :
    vfValRank vs[i] < vfListRank vs := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
    cases i with
    | zero => simp [vfListRank]; omega
    | succ j =>
      have h := ih (by simpa using hi : j < ws.length)
      simp only [List.getElem_cons_succ, vfListRank]
      omega

private theorem objRank_lt {es : List (Bytes × Value)} {i : Nat} (hi : i < es.length) :
    vfValRank (es[i]).2 < vfObjRank es := by
  induction es generalizing i with
  | nil => simp at hi
  | cons kv rest ih =>
    cases i with
    | zero => simp [vfObjRank]; omega
    | succ j =>
      have h := ih (by simpa using hi : j < rest.length)
      simp only [List.getElem_cons_succ, vfObjRank]
      omega

private theorem retI32Const {lc : Locals} {m : Mem} {ro : Bool} (n : Nat) :
    ExS Gen.prog ⟨lc, m, ro⟩ (.ret (some (.const (.int IntTy.i32 n))))
      (.ret (some (.int IntTy.i32 n))) ⟨lc, m, ro⟩ :=
  ExS.ret (EvE.const _)

private theorem truthyBool (b : Bool) : truthy (boolVal b) = .ok b := by
  cases b <;> rfl

private theorem nfFieldPtr {lc : Locals} {m : Mem} {ro : Bool} {e : Expr} {b o off : Nat}
    {blk : Block} (he : EvE Gen.prog ⟨lc, m, ro⟩ e (.ptr b o))
    (hm : m b = some blk) (h : o + off ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.field e off) (.ptr b (o + off)) := by
  refine EvE.field he ?_
  simp [ptrAddN, hm, h]

private theorem nfLoadI32Fld {lc : Locals} {m : Mem} {ro : Bool} {e : Expr} {b q v : Nat}
    {blk : Block} (he : EvE Gen.prog ⟨lc, m, ro⟩ e (.ptr b q))
    (hm : m b = some blk) (hf : Fld32 blk q v) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.load (.int IntTy.u32) e) (.int IntTy.u32 v) := by
  refine EvE.load he ?_
  have h4 : q + 4 ≤ blk.length := hf.1
  simp only [load, readBytes, hm, show Ty.size (.int IntTy.u32) = 4 from rfl, h4, ite_true, Res.bind_eq, Res.bind_ok]
  rw [hf.2.1, decodeLE_encodeLE]
  simp only [Nat.mod_eq_of_lt hf.2.2]
  rfl

private theorem ptrUnpack_pack0 {a : Nat} (ha : a < 4294967296) :
    ptrUnpack (ptrPack (.ptr a 0)) = .ptr a 0 := by
  dsimp only [ptrUnpack, ptrPack]
  split
  · rename_i h; omega
  · congr 1 <;> omega

private theorem ptrPack_lt_u64 {a : Nat} (ha : a < 4294967296) :
    ptrPack (.ptr a 0) < 18446744073709551616 := by
  have hpa : ptrPack (.ptr a 0) = 1 + a * 4294967296 := by dsimp only [ptrPack]; omega
  omega

private theorem nfLoadPtrFldPack {lc : Locals} {m : Mem} {ro : Bool} {e : Expr} {b q a : Nat}
    {blk : Block} (he : EvE Gen.prog ⟨lc, m, ro⟩ e (.ptr b q))
    (hm : m b = some blk) (hf : Fld blk q (ptrPack (.ptr a 0))) (ha : a < 4294967296) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.load .ptr e) (.ptr a 0) := by
  refine EvE.load he ?_
  have h8 : q + 8 ≤ blk.length := hf.1
  have hv := ptrPack_lt_u64 ha
  have hv256 : ptrPack (.ptr a 0) < 256 ^ 8 := by
    rw [show (256 : Nat) ^ 8 = 18446744073709551616 from by decide]
    exact hv
  simp only [load, readBytes, hm, show Ty.size .ptr = 8 from rfl, h8, ite_true, Res.bind_eq, Res.bind_ok]
  rw [hf.2.1, decodeLE_encodeLE, Nat.mod_eq_of_lt hv256, ptrUnpack_pack0 ha]
  rfl


private theorem nfTypeEqEv {lc : Locals} {m : Mem} {ro : Bool} {b o n t : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk) (hf : Fld32 blk o n)
    (hn : n < 2147483648) (ht : t < 4294967296) :
    EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .eq (some IntTy.u32)
        (.cast IntTy.u32 (.load (.int IntTy.u32) (.field (.var 0) 0)))
        (.const (.int IntTy.u32 t))) (boolVal (decide (n = t))) := by
  have hvar : EvE Gen.prog ⟨lc, m, ro⟩ (.var 0) (.ptr b o) := EvE.var h0
  have hfield : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 0) (.ptr b (o + 0)) :=
    nfFieldPtr hvar hm (by have := hf.1; omega)
  have hload : EvE Gen.prog ⟨lc, m, ro⟩ (.load (.int IntTy.u32) (.field (.var 0) 0))
      (.int IntTy.u32 n) := by
    have h := nfLoadI32Fld hfield hm hf
    simpa using h
  have hcast : EvE Gen.prog ⟨lc, m, ro⟩
      (.cast IntTy.u32 (.load (.int IntTy.u32) (.field (.var 0) 0))) (.int IntTy.u32 n) := by
    refine EvE.cast hload ?_
    simp [evalCast, IntTy.u32, IntTy.modulus, Nat.mod_eq_of_lt hf.2.2]
  refine EvE.bin hcast (EvE.const _) ?_
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32]

private theorem nfLnotIsfiniteEv {s : State} {a : Expr} {w : Nat}
    (hw : w < 18446744073709551616) (ha : EvE Gen.prog s a (.f64 w)) :
    EvE Gen.prog s (.un .lnot IntTy.i32 (.call 115 [a])) (boolVal (b64NonfiniteBits w)) := by
  have hc : EvE Gen.prog s (.call 115 [a])
      (boolVal (decide (w &&& 9218868437227405312 ≠ 9218868437227405312))) := by
    refine EvE.call (fn := Gen.tg3__isfinite) (EvArgs.cons ha EvArgs.nil) rfl rfl (ExS.ret
      (EvE.bin (EvE.bin (aevCastU64 (EvE.f64ToBits (EvE.var (by simp [frameLocals, Gen.tg3__isfinite])) rfl) hw) (EvE.const _)
        (v := .int IntTy.u64 (w &&& 9218868437227405312)) ?_) (EvE.const _) ?_))
    · simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64]
    · simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus]
  refine EvE.un hc ?_
  unfold b64NonfiniteBits
  by_cases h : w &&& 0x7ff0000000000000 = 9218868437227405312 <;>
    simp [h, evalUn, truthy, boolVal]

private theorem valListAt_nth {m : Mem} {ab base : Nat} {vs : List Value} {ids : List Nat} {i : Nat}
    (h : ValListAt m ab base vs ids) (hi : i < vs.length) :
    ∃ o ids', o = base + 24 * i ∧ ValAt m ab o vs[i] ids' := by
  induction vs generalizing base ids i with
  | nil => simp at hi
  | cons w ws ih =>
    cases h with
    | cons hv htail =>
      cases i with
      | zero => exact ⟨base, _, by omega, by simpa using hv⟩
      | succ j =>
        have hj : j < ws.length := by simpa using hi
        obtain ⟨o', ids', ho', hv'⟩ := ih htail hj
        exact ⟨o', ids', by rw [ho']; omega, by simpa using hv'⟩

private theorem objListAt_nth {m : Mem} {ab base : Nat} {es : List (Bytes × Value)} {ids : List Nat} {i : Nat}
    (h : ObjListAt m ab base es ids) (hi : i < es.length) :
    ∃ vptr vids, vptr < 4294967295 ∧ vptr ≠ allocMetaBlockId ∧
      (∃ vblk : Block, m vptr = some vblk ∧ 24 ≤ vblk.length) ∧
      ValAt m vptr 0 es[i].2 vids ∧
      (∃ blk : Block, m ab = some blk ∧
        Fld blk (base + 24 * i + 16) (ptrPack (.ptr vptr 0))) := by
  induction es generalizing base ids i with
  | nil => simp at hi
  | cons kv rest ih =>
    cases h with
    | cons_nil hvlt hvne hblk hv hcons htail =>
      cases i with
      | zero =>
        obtain ⟨blk, hmab, hlen, _, _, hf16⟩ := hcons
        exact ⟨_, _, hvlt, hvne, hblk, by simpa using hv, blk, hmab, by
          have : base + 24 * 0 + 16 = base + 16 := by omega
          rw [this]; exact hf16⟩
      | succ j =>
        obtain ⟨vp, vids, h1, h2, h3, h4, h5⟩ := ih htail (by simpa using hi : j < rest.length)
        refine ⟨vp, vids, h1, h2, h3, by simpa using h4, ?_⟩
        obtain ⟨blk, hmab, hfld⟩ := h5
        refine ⟨blk, hmab, ?_⟩
        have he : (base + 24) + 24 * j + 16 = base + 24 * (j + 1) + 16 := by omega
        rwa [he] at hfld
    | cons_some hklt hkbne hkbmeta hmk hklen hktake hcons hvlt hvne hblk hv hvcons htail =>
      cases i with
      | zero =>
        obtain ⟨blk, hmab, hfld⟩ := hvcons
        exact ⟨_, _, hvlt, hvne, hblk, by simpa using hv, blk, hmab, by
          have : base + 24 * 0 + 16 = base + 16 := by omega
          rw [this]; exact hfld⟩
      | succ j =>
        obtain ⟨vp, vids, h1, h2, h3, h4, h5⟩ := ih htail (by simpa using hi : j < rest.length)
        refine ⟨vp, vids, h1, h2, h3, by simpa using h4, ?_⟩
        obtain ⟨blk, hmab, hfld⟩ := h5
        refine ⟨blk, hmab, ?_⟩
        have he : (base + 24) + 24 * j + 16 = base + 24 * (j + 1) + 16 := by omega
        rwa [he] at hfld

private theorem nfExsInc {lc : Locals} {m : Mem} {ro : Bool} {i : Nat}
    (h1 : lc 1 = some (.int IntTy.u64 i)) (hi : i + 1 < 18446744073709551616) :
    ExS Gen.prog ⟨lc, m, ro⟩
      (.set 1 (.cast IntTy.u64 (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var 1))
        (.const (.int IntTy.u64 1))))) .normal
      ⟨lc.upd 1 (.int IntTy.u64 (i + 1)), m, ro⟩ := by
  have hvar : EvE Gen.prog ⟨lc, m, ro⟩ (.var 1) (.int IntTy.u64 i) := EvE.var h1
  have hcast1 := aevCastU64 hvar (by omega : i < 18446744073709551616)
  have hone : EvE Gen.prog ⟨lc, m, ro⟩ (.const (.int IntTy.u64 1)) (.int IntTy.u64 1) := EvE.const _
  have hadd := aevAddU64 hcast1 hone (by omega) (by decide) hi
  exact ExS.set (aevCastU64 hadd hi)

private theorem nfSetI0 {lc : Locals} {m : Mem} {ro : Bool} :
    ExS Gen.prog ⟨lc, m, ro⟩ (.set 1 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal
      ⟨lc.upd 1 (.int IntTy.u64 0), m, ro⟩ := by
  have hc : EvE Gen.prog ⟨lc, m, ro⟩ (.cast IntTy.u64 (.const (.int IntTy.i32 0)))
      (.int IntTy.u64 0) := EvE.cast (EvE.const _) vfree_cast_u64_i32_zero
  exact ExS.set hc

private theorem evItemsIdx {lc : Locals} {m : Mem} {ro : Bool} {b o ab i cnt : Nat}
    {blk ablk : Block}
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.int IntTy.u64 i))
    (hm : m b = some blk) (hlen : o + 24 ≤ blk.length)
    (hf : Fld blk (o + 8) (ptrPack (.ptr ab 0))) (hab_lt : ab < 4294967296)
    (hmab : m ab = some ablk) (hi : i < cnt) (hblk : Fld blk (o + 16) cnt)
    (hlenab : 24 * cnt ≤ ablk.length) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.index vfItemsE (.var 1) 24) (.ptr ab (i * 24)) := by
  have hf8 : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 8) (.ptr b (o + 8)) :=
    nfFieldPtr (EvE.var h0) hm (by omega)
  have hfu : EvE Gen.prog ⟨lc, m, ro⟩ vfUnion (.ptr b (o + 8)) :=
    nfFieldPtr hf8 hm (by omega)
  have hf8' : EvE Gen.prog ⟨lc, m, ro⟩ (.field vfUnion 0) (.ptr b (o + 8)) :=
    nfFieldPtr hfu hm (by omega)
  have hitems : EvE Gen.prog ⟨lc, m, ro⟩ vfItemsE (.ptr ab 0) :=
    nfLoadPtrFldPack hf8' hm hf hab_lt
  refine EvE.index hitems (EvE.var h1) ?_
  simp only [IntTy.u64, IntTy.signed, Bool.false_eq_true, ite_false]
  simp [ptrAddN, hmab, show i * 24 ≤ ablk.length by omega]

/-- Spec of a statement-level body evaluation of function 295 returning into fresh local state. -/
def BodyIH (R : Nat) : Prop :=
  ∀ (b o : Nat) (w : Value) (ids : List Nat) (lc : Locals) (m : Mem) (ro : Bool),
    vfValRank w < R → ValAt m b o w ids → lc 0 = some (.ptr b o) →
    ∃ lc', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3__json_tree_has_nonfinite.body
      (.ret (some (boolVal (valNonfinite w)))) ⟨lc', m, ro⟩

private theorem listNonfinite_false_of {vs : List Value}
    (hp : ∀ j (hj : j < vs.length), valNonfinite vs[j] = false) : listNonfinite vs = false := by
  induction vs with
  | nil => rfl
  | cons w ws ih =>
    have h0 : valNonfinite w = false := hp 0 (by simp)
    have hws : listNonfinite ws = false := ih (fun j hj =>
      hp (j + 1) (by simpa using hj))
    simp [listNonfinite, h0, hws]

private theorem objNonfinite_false_of {es : List (Bytes × Value)}
    (hp : ∀ j (hj : j < es.length), valNonfinite es[j].2 = false) : objNonfinite es = false := by
  induction es with
  | nil => rfl
  | cons kv rest ih =>
    have h0 : valNonfinite kv.2 = false := hp 0 (by simp)
    have hrest : objNonfinite rest = false := ih (fun j hj =>
      hp (j + 1) (by simpa using hj))
    simp [objNonfinite, h0, hrest]

private theorem listNonfinite_true_nth {vs : List Value} {i : Nat} (hi : i < vs.length)
    (h : valNonfinite vs[i] = true) : listNonfinite vs = true := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
    cases i with
    | zero =>
      have h0 : valNonfinite w = true := by simpa using h
      simp [listNonfinite, h0]
    | succ j =>
      have hj : j < ws.length := by simpa using hi
      have hj' : valNonfinite ws[j] = true := by simpa using h
      simp [listNonfinite, ih hj hj']

private theorem objNonfinite_true_nth {es : List (Bytes × Value)} {i : Nat} (hi : i < es.length)
    (h : valNonfinite es[i].2 = true) : objNonfinite es = true := by
  induction es generalizing i with
  | nil => simp at hi
  | cons kv rest ih =>
    cases i with
    | zero =>
      have h0 : valNonfinite kv.2 = true := by simpa using h
      simp [objNonfinite, h0]
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      have hj' : valNonfinite rest[j].2 = true := by simpa using h
      simp [objNonfinite, ih hj hj']

private theorem nfLoop0BodyCond {lc : Locals} {m : Mem} {ro : Bool} {b o cnt i : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.int IntTy.u64 i))
    (hm : m b = some blk) (hlen : o + 24 ≤ blk.length)
    (hcnt : Fld blk (o + 16) cnt) (hi : i < cnt) :
    EvE Gen.prog ⟨lc, m, ro⟩ vfLoopCond (boolVal true) := by
  have h := vfree_evLoopCond (rr := ro) h0 h1 hm hlen hcnt (by have := hcnt.2.2; omega)
  simpa [hi] using h

private theorem nfLoop0BodyCondFalse {lc : Locals} {m : Mem} {ro : Bool} {b o cnt i : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.int IntTy.u64 i))
    (hm : m b = some blk) (hlen : o + 24 ≤ blk.length)
    (hcnt : Fld blk (o + 16) cnt) (hi : cnt ≤ i) (hi64 : i < 18446744073709551616) :
    EvE Gen.prog ⟨lc, m, ro⟩ vfLoopCond (boolVal false) := by
  have h := vfree_evLoopCond (rr := ro) h0 h1 hm hlen hcnt hi64
  simpa [show ¬ i < cnt by omega] using h

private theorem nfLoop0_spec {R : Nat} (ih : BodyIH R) {m : Mem} {ro : Bool}
    {vs : List Value} {ab : Nat} (hab_lt : ab < 4294967296)
    (ablk : Block) (hmab : m ab = some ablk) (halen : 24 * vs.length ≤ ablk.length)
    (hrank : ∀ j (hj : j < vs.length), vfValRank vs[j] < R)
    {vids : List Nat} (hvl : ValListAt m ab 0 vs vids) :
    ∀ (fuel i : Nat) (lc : Locals) (b o : Nat) (blk : Block),
      i ≤ vs.length → vs.length - i ≤ fuel →
      lc 0 = some (.ptr b o) → lc 1 = some (.int IntTy.u64 i) →
      m b = some blk → o + 24 ≤ blk.length →
      Fld blk (o + 8) (ptrPack (.ptr ab 0)) → Fld blk (o + 16) vs.length →
      (∀ j (hj : j < vs.length), j < i → valNonfinite vs[j] = false) →
      ∃ r lc', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3__json_tree_has_nonfinite_loop0 r ⟨lc', m, ro⟩ ∧
        ((r = .normal ∧ listNonfinite vs = false) ∨
         (r = .ret (some (.int IntTy.i32 1)) ∧ listNonfinite vs = true)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i lc b o blk hle hfuel h0 h1 hm hlen hf hcnt hp
    have hi : i = vs.length := by omega
    subst hi
    have hclt := hcnt.2.2
    have hcf := nfLoop0BodyCondFalse (ro := ro) h0 h1 hm hlen hcnt (by omega) (by omega)
    have hite : ExS Gen.prog ⟨lc, m, ro⟩
        (.ite vfLoopCond
          (.ite (.call 295 [(.index vfItemsE (.var 1) 24)])
            (.ret (some (.const (.int IntTy.i32 1)))) .skip)
          .brk) .brk ⟨lc, m, ro⟩ :=
      ExS.ite (a := _) (bc := false) hcf (truthy_boolVal false) ExS.brk
    refine ⟨.normal, lc, ExS.loop_brk hite, Or.inl ⟨rfl, ?_⟩⟩
    exact listNonfinite_false_of (fun j hj => hp j hj (by omega))
  | succ fuel ihFuel =>
    intro i lc b o blk hle hfuel h0 h1 hm hlen hf hcnt hp
    by_cases hiEq : i = vs.length
    · subst hiEq
      have hclt := hcnt.2.2
      have hcf := nfLoop0BodyCondFalse (ro := ro) h0 h1 hm hlen hcnt (by omega) (by omega)
      have hite : ExS Gen.prog ⟨lc, m, ro⟩
          (.ite vfLoopCond
            (.ite (.call 295 [(.index vfItemsE (.var 1) 24)])
              (.ret (some (.const (.int IntTy.i32 1)))) .skip)
            .brk) .brk ⟨lc, m, ro⟩ :=
        ExS.ite (bc := false) hcf (truthy_boolVal false) ExS.brk
      refine ⟨.normal, lc, ExS.loop_brk hite, Or.inl ⟨rfl, ?_⟩⟩
      exact listNonfinite_false_of (fun j hj => hp j hj (by omega))
    · have hiLt : i < vs.length := by omega
      have hct := nfLoop0BodyCond (ro := ro) h0 h1 hm hlen hcnt hiLt
      have hidx := evItemsIdx (ro := ro) h0 h1 hm hlen hf hab_lt hmab hiLt hcnt halen
      obtain ⟨oEl, idsEl, hoEl, hvEl⟩ := valListAt_nth hvl hiLt
      have hoEl' : oEl = i * 24 := by omega
      subst hoEl'
      obtain ⟨lcR, hbodyR⟩ := ih ab (i * 24) vs[i] idsEl (frameLocals [0] [.ptr ab (i * 24)]) m true
        (hrank i hiLt) hvEl (by simp [frameLocals])
      have hargs : EvArgs Gen.prog ⟨lc, m, ro⟩ [(.index vfItemsE (.var 1) 24)] [.ptr ab (i * 24)] :=
        EvArgs.cons hidx EvArgs.nil
      have hcallE : EvE Gen.prog ⟨lc, m, ro⟩ (.call 295 [(.index vfItemsE (.var 1) 24)])
          (boolVal (valNonfinite vs[i])) :=
        EvE.call (fn := Gen.tg3__json_tree_has_nonfinite) hargs rfl rfl hbodyR
      by_cases hnf : valNonfinite vs[i] = true
      · rw [hnf] at hcallE
        have hinner : ExS Gen.prog ⟨lc, m, ro⟩
            (.ite (.call 295 [(.index vfItemsE (.var 1) 24)])
              (.ret (some (.const (.int IntTy.i32 1)))) .skip)
            (.ret (some (.int IntTy.i32 1))) ⟨lc, m, ro⟩ :=
          ExS.ite (bc := true) hcallE (truthy_boolVal true) (retI32Const 1)
        have hbodyIt : ExS Gen.prog ⟨lc, m, ro⟩
            (.ite vfLoopCond
              (.ite (.call 295 [(.index vfItemsE (.var 1) 24)])
                (.ret (some (.const (.int IntTy.i32 1)))) .skip)
              .brk) (.ret (some (.int IntTy.i32 1))) ⟨lc, m, ro⟩ :=
          ExS.ite (bc := true) hct (truthy_boolVal true) hinner
        refine ⟨.ret (some (.int IntTy.i32 1)), lc, ExS.loop_ret hbodyIt, Or.inr ⟨rfl, ?_⟩⟩
        exact listNonfinite_true_nth hiLt hnf
      · have hnfF : valNonfinite vs[i] = false := by
          cases hval : valNonfinite vs[i] with
          | false => rfl
          | true => exact absurd hval hnf
        rw [hnfF] at hcallE
        have hinner : ExS Gen.prog ⟨lc, m, ro⟩
            (.ite (.call 295 [(.index vfItemsE (.var 1) 24)])
              (.ret (some (.const (.int IntTy.i32 1)))) .skip)
            .normal ⟨lc, m, ro⟩ :=
          ExS.ite (bc := false) hcallE (truthy_boolVal false) ExS.skip
        have hbodyIt : ExS Gen.prog ⟨lc, m, ro⟩
            (.ite vfLoopCond
              (.ite (.call 295 [(.index vfItemsE (.var 1) 24)])
                (.ret (some (.const (.int IntTy.i32 1)))) .skip)
              .brk) .normal ⟨lc, m, ro⟩ :=
          ExS.ite (bc := true) hct (truthy_boolVal true) hinner
        have hi64 : i + 1 < 18446744073709551616 := by
          have := hcnt.2.2; omega
        have hstep := nfExsInc (m := m) (ro := ro) h1 hi64
        have hp' : ∀ j (hj : j < vs.length), j < i + 1 → valNonfinite vs[j] = false := by
          intro j hj hjlt
          by_cases hji : j = i
          · subst hji; exact hnfF
          · exact hp j hj (by omega)
        have h0' : (lc.upd 1 (.int IntTy.u64 (i + 1))) 0 = some (.ptr b o) := by
          simpa [Locals.upd] using h0
        have h1' : (lc.upd 1 (.int IntTy.u64 (i + 1))) 1 = some (.int IntTy.u64 (i + 1)) := by
          simp
        obtain ⟨r', lc'', hloop', hpost'⟩ := ihFuel (i + 1) (lc.upd 1 (.int IntTy.u64 (i + 1)))
          b o blk (by omega) (by omega) h0' h1' hm hlen hf hcnt hp'
        have hloopFull : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3__json_tree_has_nonfinite_loop0 r' ⟨lc'', m, ro⟩ := by
          rw [show Gen.tg3__json_tree_has_nonfinite_loop0 = .loop
              (.ite vfLoopCond
                (.ite (.call 295 [(.index vfItemsE (.var 1) 24)])
                  (.ret (some (.const (.int IntTy.i32 1)))) .skip)
                .brk)
              vfInc from rfl]
          exact ExS.loop_next hbodyIt (Or.inl rfl) hstep hloop'
        exact ⟨r', lc'', hloopFull, hpost'⟩

private theorem nfLoop1_spec {R : Nat} (ih : BodyIH R) {m : Mem} {ro : Bool}
    {es : List (Bytes × Value)} {ab : Nat} (hab_lt : ab < 4294967296)
    (ablk : Block) (hmab : m ab = some ablk) (halen : 24 * es.length ≤ ablk.length)
    (hrank : ∀ j (hj : j < es.length), vfValRank es[j].2 < R)
    {eids : List Nat} (hobj : ObjListAt m ab 0 es eids) :
    ∀ (fuel i : Nat) (lc : Locals) (b o : Nat) (blk : Block),
      i ≤ es.length → es.length - i ≤ fuel →
      lc 0 = some (.ptr b o) → lc 1 = some (.int IntTy.u64 i) →
      m b = some blk → o + 24 ≤ blk.length →
      Fld blk (o + 8) (ptrPack (.ptr ab 0)) → Fld blk (o + 16) es.length →
      (∀ j (hj : j < es.length), j < i → valNonfinite es[j].2 = false) →
      ∃ r lc', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3__json_tree_has_nonfinite_loop1 r ⟨lc', m, ro⟩ ∧
        ((r = .normal ∧ objNonfinite es = false) ∨
         (r = .ret (some (.int IntTy.i32 1)) ∧ objNonfinite es = true)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i lc b o blk hle hfuel h0 h1 hm hlen hf hcnt hp
    have hi : i = es.length := by omega
    subst hi
    have hclt := hcnt.2.2
    have hcf := nfLoop0BodyCondFalse (ro := ro) h0 h1 hm hlen hcnt (by omega) (by omega)
    have hite : ExS Gen.prog ⟨lc, m, ro⟩
        (.ite vfLoopCond
          (.ite (.call 295 [vfValLoad])
            (.ret (some (.const (.int IntTy.i32 1)))) .skip)
          .brk) .brk ⟨lc, m, ro⟩ :=
      ExS.ite (a := _) (bc := false) hcf (truthy_boolVal false) ExS.brk
    refine ⟨.normal, lc, ExS.loop_brk hite, Or.inl ⟨rfl, ?_⟩⟩
    exact objNonfinite_false_of (fun j hj => hp j hj (by omega))
  | succ fuel ihFuel =>
    intro i lc b o blk hle hfuel h0 h1 hm hlen hf hcnt hp
    by_cases hiEq : i = es.length
    · subst hiEq
      have hclt := hcnt.2.2
      have hcf := nfLoop0BodyCondFalse (ro := ro) h0 h1 hm hlen hcnt (by omega) (by omega)
      have hite : ExS Gen.prog ⟨lc, m, ro⟩
          (.ite vfLoopCond
            (.ite (.call 295 [vfValLoad])
              (.ret (some (.const (.int IntTy.i32 1)))) .skip)
            .brk) .brk ⟨lc, m, ro⟩ :=
        ExS.ite (bc := false) hcf (truthy_boolVal false) ExS.brk
      refine ⟨.normal, lc, ExS.loop_brk hite, Or.inl ⟨rfl, ?_⟩⟩
      exact objNonfinite_false_of (fun j hj => hp j hj (by omega))
    · have hiLt : i < es.length := by omega
      have hct := nfLoop0BodyCond (ro := ro) h0 h1 hm hlen hcnt hiLt
      have hidx := evItemsIdx (ro := ro) h0 h1 hm hlen hf hab_lt hmab hiLt hcnt halen
      have hfield : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.index vfItemsE (.var 1) 24) 16)
          (.ptr ab (i * 24 + 16)) :=
        nfFieldPtr hidx hmab (by omega)
      obtain ⟨vptr, vids, hvlt, _, _, hvAt, blkA, hmabA, hfld⟩ := objListAt_nth hobj hiLt
      have hblkA : blkA = ablk := Option.some.inj (hmabA.symm.trans hmab)
      subst blkA
      have hfld' : Fld ablk (i * 24 + 16) (ptrPack (.ptr vptr 0)) := by
        have he : i * 24 + 16 = 0 + 24 * i + 16 := by omega
        rw [he]; exact hfld
      have hload : EvE Gen.prog ⟨lc, m, ro⟩ vfValLoad (.ptr vptr 0) :=
        nfLoadPtrFldPack hfield hmab hfld' (by omega)
      obtain ⟨lcR, hbodyR⟩ := ih vptr 0 es[i].2 vids (frameLocals [0] [.ptr vptr 0]) m true
        (hrank i hiLt) hvAt (by simp [frameLocals])
      have hargs : EvArgs Gen.prog ⟨lc, m, ro⟩ [vfValLoad] [.ptr vptr 0] :=
        EvArgs.cons hload EvArgs.nil
      have hcallE : EvE Gen.prog ⟨lc, m, ro⟩ (.call 295 [vfValLoad])
          (boolVal (valNonfinite es[i].2)) :=
        EvE.call (fn := Gen.tg3__json_tree_has_nonfinite) hargs rfl rfl hbodyR
      by_cases hnf : valNonfinite es[i].2 = true
      · rw [hnf] at hcallE
        have hinner : ExS Gen.prog ⟨lc, m, ro⟩
            (.ite (.call 295 [vfValLoad])
              (.ret (some (.const (.int IntTy.i32 1)))) .skip)
            (.ret (some (.int IntTy.i32 1))) ⟨lc, m, ro⟩ :=
          ExS.ite (bc := true) hcallE (truthy_boolVal true) (retI32Const 1)
        have hbodyIt : ExS Gen.prog ⟨lc, m, ro⟩
            (.ite vfLoopCond
              (.ite (.call 295 [vfValLoad])
                (.ret (some (.const (.int IntTy.i32 1)))) .skip)
              .brk) (.ret (some (.int IntTy.i32 1))) ⟨lc, m, ro⟩ :=
          ExS.ite (bc := true) hct (truthy_boolVal true) hinner
        refine ⟨.ret (some (.int IntTy.i32 1)), lc, ExS.loop_ret hbodyIt, Or.inr ⟨rfl, ?_⟩⟩
        exact objNonfinite_true_nth hiLt hnf
      · have hnfF : valNonfinite es[i].2 = false := by
          cases hval : valNonfinite es[i].2 with
          | false => rfl
          | true => exact absurd hval hnf
        rw [hnfF] at hcallE
        have hinner : ExS Gen.prog ⟨lc, m, ro⟩
            (.ite (.call 295 [vfValLoad])
              (.ret (some (.const (.int IntTy.i32 1)))) .skip)
            .normal ⟨lc, m, ro⟩ :=
          ExS.ite (bc := false) hcallE (truthy_boolVal false) ExS.skip
        have hbodyIt : ExS Gen.prog ⟨lc, m, ro⟩
            (.ite vfLoopCond
              (.ite (.call 295 [vfValLoad])
                (.ret (some (.const (.int IntTy.i32 1)))) .skip)
              .brk) .normal ⟨lc, m, ro⟩ :=
          ExS.ite (bc := true) hct (truthy_boolVal true) hinner
        have hi64 : i + 1 < 18446744073709551616 := by
          have := hcnt.2.2; omega
        have hstep := nfExsInc (m := m) (ro := ro) h1 hi64
        have hp' : ∀ j (hj : j < es.length), j < i + 1 → valNonfinite es[j].2 = false := by
          intro j hj hjlt
          by_cases hji : j = i
          · subst hji; exact hnfF
          · exact hp j hj (by omega)
        have h0' : (lc.upd 1 (.int IntTy.u64 (i + 1))) 0 = some (.ptr b o) := by
          simpa [Locals.upd] using h0
        have h1' : (lc.upd 1 (.int IntTy.u64 (i + 1))) 1 = some (.int IntTy.u64 (i + 1)) := by
          simp
        obtain ⟨r', lc'', hloop', hpost'⟩ := ihFuel (i + 1) (lc.upd 1 (.int IntTy.u64 (i + 1)))
          b o blk (by omega) (by omega) h0' h1' hm hlen hf hcnt hp'
        have hloopFull : ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3__json_tree_has_nonfinite_loop1 r' ⟨lc'', m, ro⟩ := by
          rw [show Gen.tg3__json_tree_has_nonfinite_loop1 = .loop
              (.ite vfLoopCond
                (.ite (.call 295 [vfValLoad])
                  (.ret (some (.const (.int IntTy.i32 1)))) .skip)
                .brk)
              vfInc from rfl]
          exact ExS.loop_next hbodyIt (Or.inl rfl) hstep hloop'
        exact ⟨r', lc'', hloopFull, hpost'⟩

private theorem nfTypeEqTrue {lc : Locals} {m : Mem} {ro : Bool} {b o tag : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk) (ht : Fld32 blk o tag) (t : Nat)
    (heq : tag = t) (htag : tag < 2147483648) :
    EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .eq (some IntTy.u32)
        (.cast IntTy.u32 (.load (.int IntTy.u32) (.field (.var 0) 0)))
        (.const (.int IntTy.u32 t))) (boolVal true) := by
  have htu : t < 4294967296 := by omega
  simpa [heq] using nfTypeEqEv (ro := ro) (t := t) h0 hm ht htag htu

private theorem nfTypeEqFalse {lc : Locals} {m : Mem} {ro : Bool} {b o tag : Nat} {blk : Block}
    (h0 : lc 0 = some (.ptr b o)) (hm : m b = some blk) (ht : Fld32 blk o tag) (t : Nat)
    (hne : tag ≠ t) (htlt : t < 4294967296) (htag : tag < 2147483648) :
    EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .eq (some IntTy.u32)
        (.cast IntTy.u32 (.load (.int IntTy.u32) (.field (.var 0) 0)))
        (.const (.int IntTy.u32 t))) (boolVal false) := by
  simpa [hne] using nfTypeEqEv (ro := ro) h0 hm ht htag htlt

private theorem nfGuardSkip {lc : Locals} {m : Mem} {ro : Bool} {b o : Nat}
    (h0 : lc 0 = some (.ptr b o)) :
    ExS Gen.prog ⟨lc, m, ro⟩
      (.ite (.un .lnot IntTy.i32 (.var 0))
        (.ret (some (.const (.int IntTy.i32 0)))) .skip) .normal ⟨lc, m, ro⟩ :=
  ExS.ite (bc := false) (evLnotPtr (EvE.var h0)) (truthy_boolVal false) ExS.skip

private theorem nfBody_of_ih {n : Nat} (ih : BodyIH n) {v : Value} {b o : Nat} {ids : List Nat}
    {lc : Locals} {m : Mem} {ro : Bool}
    (hr : vfValRank v ≤ n) (hval : ValAt m b o v ids) (h0 : lc 0 = some (.ptr b o)) :
    ∃ lc', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3__json_tree_has_nonfinite.body
      (.ret (some (boolVal (valNonfinite v)))) ⟨lc', m, ro⟩ := by
  have hg := nfGuardSkip (m := m) (ro := ro) h0
  cases hval with
  | @real b o blk x hm hbm hlen ht hx =>
    simp only [valNonfinite]
    refine ⟨lc, ExS.seq hg (ExS.seq_ret ?_)⟩
    have hc3 := nfTypeEqTrue (ro := ro) h0 hm ht 3 rfl (by decide)
    refine ExS.ite (bc := true) hc3 (truthy_boolVal true) ?_
    have hf8 : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 8) (.ptr b (o + 8)) :=
      nfFieldPtr (EvE.var h0) hm (by omega)
    have hf80 : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.field (.var 0) 8) 0) (.ptr b (o + 8)) :=
      nfFieldPtr hf8 hm (by omega)
    exact ExS.ret (nfLnotIsfiniteEv hx.2.2 (evLoadF64Fld hf80 hm hx))
  | @null b o blk hm hbm hlen ht =>
    simp only [valNonfinite, boolVal, ite_false, ite_true]
    refine ⟨lc, ExS.seq hg (ExS.seq_ret ?_)⟩
    have hc3 := nfTypeEqFalse (ro := ro) h0 hm ht 3 (by decide) (by decide) (by decide)
    have hc5 := nfTypeEqFalse (ro := ro) h0 hm ht 5 (by decide) (by decide) (by decide)
    have hc6 := nfTypeEqFalse (ro := ro) h0 hm ht 6 (by decide) (by decide) (by decide)
    have hc0 := nfTypeEqTrue (ro := ro) h0 hm ht 0 rfl (by decide)
    refine ExS.ite (bc := false) hc3 (truthy_boolVal false) ?_
    refine ExS.ite (bc := false) hc5 (truthy_boolVal false) ?_
    refine ExS.ite (bc := false) hc6 (truthy_boolVal false) ?_
    exact ExS.ite (bc := true) hc0 (truthy_boolVal true) (retI32Const 0)
  | @bool b o blk v hm hbm hlen ht hb =>
    simp only [valNonfinite, boolVal, ite_false, ite_true]
    refine ⟨lc, ExS.seq hg (ExS.seq_ret ?_)⟩
    have hc3 := nfTypeEqFalse (ro := ro) h0 hm ht 3 (by decide) (by decide) (by decide)
    have hc5 := nfTypeEqFalse (ro := ro) h0 hm ht 5 (by decide) (by decide) (by decide)
    have hc6 := nfTypeEqFalse (ro := ro) h0 hm ht 6 (by decide) (by decide) (by decide)
    have hc0 := nfTypeEqFalse (ro := ro) h0 hm ht 0 (by decide) (by decide) (by decide)
    have hc1 := nfTypeEqTrue (ro := ro) h0 hm ht 1 rfl (by decide)
    refine ExS.ite (bc := false) hc3 (truthy_boolVal false) ?_
    refine ExS.ite (bc := false) hc5 (truthy_boolVal false) ?_
    refine ExS.ite (bc := false) hc6 (truthy_boolVal false) ?_
    refine ExS.ite (bc := false) hc0 (truthy_boolVal false) ?_
    exact ExS.ite (bc := true) hc1 (truthy_boolVal true) (retI32Const 0)
  | @int b o blk n hm hbm hlen ht hval =>
    simp only [valNonfinite, boolVal, ite_false, ite_true]
    refine ⟨lc, ExS.seq hg (ExS.seq_ret ?_)⟩
    have hc3 := nfTypeEqFalse (ro := ro) h0 hm ht 3 (by decide) (by decide) (by decide)
    have hc5 := nfTypeEqFalse (ro := ro) h0 hm ht 5 (by decide) (by decide) (by decide)
    have hc6 := nfTypeEqFalse (ro := ro) h0 hm ht 6 (by decide) (by decide) (by decide)
    have hc0 := nfTypeEqFalse (ro := ro) h0 hm ht 0 (by decide) (by decide) (by decide)
    have hc1 := nfTypeEqFalse (ro := ro) h0 hm ht 1 (by decide) (by decide) (by decide)
    have hc2 := nfTypeEqTrue (ro := ro) h0 hm ht 2 rfl (by decide)
    refine ExS.ite (bc := false) hc3 (truthy_boolVal false) ?_
    refine ExS.ite (bc := false) hc5 (truthy_boolVal false) ?_
    refine ExS.ite (bc := false) hc6 (truthy_boolVal false) ?_
    refine ExS.ite (bc := false) hc0 (truthy_boolVal false) ?_
    refine ExS.ite (bc := false) hc1 (truthy_boolVal false) ?_
    exact ExS.ite (bc := true) hc2 (truthy_boolVal true) (retI32Const 0)
  | @string b o blk s p ids hm hbm hlen ht hf1 hf2 hstr hnd hne =>
    simp only [valNonfinite, boolVal, ite_false, ite_true]
    refine ⟨lc, ExS.seq hg (ExS.seq_ret ?_)⟩
    have hc3 := nfTypeEqFalse (ro := ro) h0 hm ht 3 (by decide) (by decide) (by decide)
    have hc5 := nfTypeEqFalse (ro := ro) h0 hm ht 5 (by decide) (by decide) (by decide)
    have hc6 := nfTypeEqFalse (ro := ro) h0 hm ht 6 (by decide) (by decide) (by decide)
    have hc0 := nfTypeEqFalse (ro := ro) h0 hm ht 0 (by decide) (by decide) (by decide)
    have hc1 := nfTypeEqFalse (ro := ro) h0 hm ht 1 (by decide) (by decide) (by decide)
    have hc2 := nfTypeEqFalse (ro := ro) h0 hm ht 2 (by decide) (by decide) (by decide)
    have hc4 := nfTypeEqTrue (ro := ro) h0 hm ht 4 rfl (by decide)
    refine ExS.ite (bc := false) hc3 (truthy_boolVal false) ?_
    refine ExS.ite (bc := false) hc5 (truthy_boolVal false) ?_
    refine ExS.ite (bc := false) hc6 (truthy_boolVal false) ?_
    refine ExS.ite (bc := false) hc0 (truthy_boolVal false) ?_
    refine ExS.ite (bc := false) hc1 (truthy_boolVal false) ?_
    refine ExS.ite (bc := false) hc2 (truthy_boolVal false) ?_
    exact ExS.ite (bc := true) hc4 (truthy_boolVal true) (retI32Const 0)
  | @array_nil b o blk hm hbm hlen ht hf hc0 =>
    simp only [valNonfinite, listNonfinite, boolVal, ite_false, ite_true]
    have hc3 := nfTypeEqFalse (ro := ro) h0 hm ht 3 (by decide) (by decide) (by decide)
    have hc5 := nfTypeEqTrue (ro := ro) h0 hm ht 5 rfl (by decide)
    have hct := nfLoop0BodyCondFalse (ro := ro)
      (lc := lc.upd 1 (.int IntTy.u64 0)) (i := 0) (cnt := 0)
      (by simpa [Locals.upd] using h0) (by simp) hm hlen hc0 (by omega) (by decide)
    have hite : ExS Gen.prog ⟨lc.upd 1 (.int IntTy.u64 0), m, ro⟩
        (.ite vfLoopCond
          (.ite (.call 295 [(.index vfItemsE (.var 1) 24)])
            (.ret (some (.const (.int IntTy.i32 1)))) .skip)
          .brk) .brk ⟨lc.upd 1 (.int IntTy.u64 0), m, ro⟩ :=
      ExS.ite (bc := false) hct (truthy_boolVal false) ExS.brk
    have hloop : ExS Gen.prog ⟨lc.upd 1 (.int IntTy.u64 0), m, ro⟩
        Gen.tg3__json_tree_has_nonfinite_loop0 .normal ⟨lc.upd 1 (.int IntTy.u64 0), m, ro⟩ :=
      ExS.loop_brk hite
    refine ⟨lc.upd 1 (.int IntTy.u64 0), ExS.seq hg (ExS.seq_ret ?_)⟩
    refine ExS.ite (bc := false) hc3 (truthy_boolVal false) ?_
    exact ExS.ite (bc := true) hc5 (truthy_boolVal true)
      (ExS.seq (ExS.seq (nfSetI0 (ro := ro)) hloop) (retI32Const 0))
  | @array_cons b o blk v vs ab vids hm hbm hlen ht hlt hne hmeta hablk hf hc hvl hnd hnot =>
    simp only [valNonfinite]
    obtain ⟨ablk, hmab, halen⟩ := hablk
    have hc3 := nfTypeEqFalse (ro := ro) h0 hm ht 3 (by decide) (by decide) (by decide)
    have hc5 := nfTypeEqTrue (ro := ro) h0 hm ht 5 rfl (by decide)
    have hrank : ∀ j (hj : j < (v :: vs).length), vfValRank (v :: vs)[j] < n := by
      intro j hj
      have h1 := listRank_lt hj
      simp only [vfValRank] at hr
      omega
    have hlc0 : (lc.upd 1 (.int IntTy.u64 0)) 0 = some (.ptr b o) := by
      simpa [Locals.upd] using h0
    have hlc1 : (lc.upd 1 (.int IntTy.u64 0)) 1 = some (.int IntTy.u64 0) := by simp
    obtain ⟨r, lcL, hloop, hpost⟩ := nfLoop0_spec ih (ro := ro) (by omega) ablk hmab halen hrank hvl
      (v :: vs).length 0 (lc.upd 1 (.int IntTy.u64 0)) b o blk (by omega) (by omega) hlc0 hlc1 hm hlen hf hc
      (by intro j hj hjlt; omega)
    refine ⟨lcL, ExS.seq hg (ExS.seq_ret ?_)⟩
    refine ExS.ite (bc := false) hc3 (truthy_boolVal false) ?_
    refine ExS.ite (bc := true) hc5 (truthy_boolVal true) ?_
    have hset0 := nfSetI0 (ro := ro) (lc := lc) (m := m)
    rcases hpost with ⟨hr, hln⟩ | ⟨hr, hln⟩
    · subst hr
      rw [hln]
      exact ExS.seq (ExS.seq hset0 hloop) (retI32Const 0)
    · subst hr
      rw [hln]
      exact ExS.seq_ret (ExS.seq hset0 hloop)
  | @object_nil b o blk hm hbm hlen ht hf hc0 =>
    simp only [valNonfinite, objNonfinite, boolVal, ite_false, ite_true]
    have hc3 := nfTypeEqFalse (ro := ro) h0 hm ht 3 (by decide) (by decide) (by decide)
    have hc5 := nfTypeEqFalse (ro := ro) h0 hm ht 5 (by decide) (by decide) (by decide)
    have hc6 := nfTypeEqTrue (ro := ro) h0 hm ht 6 rfl (by decide)
    have hct := nfLoop0BodyCondFalse (ro := ro)
      (lc := lc.upd 1 (.int IntTy.u64 0)) (i := 0) (cnt := 0)
      (by simpa [Locals.upd] using h0) (by simp) hm hlen hc0 (by omega) (by decide)
    have hite : ExS Gen.prog ⟨lc.upd 1 (.int IntTy.u64 0), m, ro⟩
        (.ite vfLoopCond
          (.ite (.call 295 [vfValLoad])
            (.ret (some (.const (.int IntTy.i32 1)))) .skip)
          .brk) .brk ⟨lc.upd 1 (.int IntTy.u64 0), m, ro⟩ :=
      ExS.ite (bc := false) hct (truthy_boolVal false) ExS.brk
    have hloop : ExS Gen.prog ⟨lc.upd 1 (.int IntTy.u64 0), m, ro⟩
        Gen.tg3__json_tree_has_nonfinite_loop1 .normal ⟨lc.upd 1 (.int IntTy.u64 0), m, ro⟩ :=
      ExS.loop_brk hite
    refine ⟨lc.upd 1 (.int IntTy.u64 0), ExS.seq hg (ExS.seq_ret ?_)⟩
    refine ExS.ite (bc := false) hc3 (truthy_boolVal false) ?_
    refine ExS.ite (bc := false) hc5 (truthy_boolVal false) ?_
    exact ExS.ite (bc := true) hc6 (truthy_boolVal true)
      (ExS.seq (ExS.seq (nfSetI0 (ro := ro)) hloop) (retI32Const 0))
  | @object_cons b o blk k v es ab eids hm hbm hlen ht hlt hne hmeta hablk hf hc hobj hnd hnot =>
    simp only [valNonfinite]
    obtain ⟨ablk, hmab, halen⟩ := hablk
    have hc3 := nfTypeEqFalse (ro := ro) h0 hm ht 3 (by decide) (by decide) (by decide)
    have hc5 := nfTypeEqFalse (ro := ro) h0 hm ht 5 (by decide) (by decide) (by decide)
    have hc6 := nfTypeEqTrue (ro := ro) h0 hm ht 6 rfl (by decide)
    have hrank : ∀ j (hj : j < ((k, v) :: es).length), vfValRank ((k, v) :: es)[j].2 < n := by
      intro j hj
      have h1 := objRank_lt hj
      simp only [vfValRank] at hr
      omega
    have hlc0 : (lc.upd 1 (.int IntTy.u64 0)) 0 = some (.ptr b o) := by
      simpa [Locals.upd] using h0
    have hlc1 : (lc.upd 1 (.int IntTy.u64 0)) 1 = some (.int IntTy.u64 0) := by simp
    obtain ⟨r, lcL, hloop, hpost⟩ := nfLoop1_spec ih (ro := ro) (by omega) ablk hmab halen hrank hobj
      ((k, v) :: es).length 0 (lc.upd 1 (.int IntTy.u64 0)) b o blk (by omega) (by omega) hlc0 hlc1 hm hlen hf hc
      (by intro j hj hjlt; omega)
    refine ⟨lcL, ExS.seq hg (ExS.seq_ret ?_)⟩
    refine ExS.ite (bc := false) hc3 (truthy_boolVal false) ?_
    refine ExS.ite (bc := false) hc5 (truthy_boolVal false) ?_
    refine ExS.ite (bc := true) hc6 (truthy_boolVal true) ?_
    have hset0 := nfSetI0 (ro := ro) (lc := lc) (m := m)
    rcases hpost with ⟨hr, hln⟩ | ⟨hr, hln⟩
    · subst hr
      rw [hln]
      exact ExS.seq (ExS.seq hset0 hloop) (retI32Const 0)
    · subst hr
      rw [hln]
      exact ExS.seq_ret (ExS.seq hset0 hloop)

/-- Body contract for `tg3__json_tree_has_nonfinite` (function id 295): on a
    `ValAt`-represented JSON value in local `0`, the body always returns and
    yields `boolVal (valNonfinite v)` without modifying memory. -/
theorem json_tree_has_nonfinite_correct {v : Value} {b o : Nat} {ids : List Nat}
    {lc : Locals} {m : Mem} {ro : Bool}
    (hval : ValAt m b o v ids) (h0 : lc 0 = some (.ptr b o)) :
    ∃ lc', ExS Gen.prog ⟨lc, m, ro⟩ Gen.tg3__json_tree_has_nonfinite.body
      (.ret (some (boolVal (valNonfinite v)))) ⟨lc', m, ro⟩ := by
  have H : ∀ n, BodyIH n := by
    intro n
    induction n with
    | zero =>
      intro b o w ids lc m ro hr hval' h0'
      omega
    | succ n ihn =>
      intro b o w ids lc m ro hr hval' h0'
      exact nfBody_of_ih (n := n) (fun b1 o1 w1 ids1 lc1 m1 ro1 hr1 hv1 h01 =>
        ihn b1 o1 w1 ids1 lc1 m1 ro1 hr1 hv1 h01) (by omega : vfValRank w ≤ n) hval' h0'
  exact H (vfValRank v + 1) b o v ids lc m ro (by omega) hval h0

/-- Statement-level call contract for `dst = tg3__json_tree_has_nonfinite(arg)`:
    stores `1` iff the pointed-to `ValAt` tree has a non-finite real leaf and `0`
    otherwise, leaving memory unchanged. -/
theorem json_tree_has_nonfinite_call_dst {lc : Locals} {m : Mem} {ro : Bool} {arg : Expr}
    {b o d : Nat} {v : Value} {ids : List Nat}
    (harg : EvE Gen.prog ⟨lc, m, ro⟩ arg (.ptr b o))
    (hval : ValAt m b o v ids) :
    ExS Gen.prog ⟨lc, m, ro⟩ (.call (some d) 295 [arg]) .normal
      ⟨lc.upd d (boolVal (valNonfinite v)), m, ro⟩ := by
  obtain ⟨lc', hbody⟩ := json_tree_has_nonfinite_correct (v := v) (b := b) (o := o) (ids := ids)
    (lc := frameLocals [0] [.ptr b o]) (m := m) (ro := ro) hval (by simp [frameLocals])
  have hargs : EvArgs Gen.prog ⟨lc, m, ro⟩ [arg] [.ptr b o] := EvArgs.cons harg EvArgs.nil
  have hf : Gen.prog 295 = some Gen.tg3__json_tree_has_nonfinite := rfl
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, ro⟩) (d := d) (f := 295)
    (fn := Gen.tg3__json_tree_has_nonfinite) hargs hf rfl hbody
  exact hcall

end GlTF.C.Proofs
