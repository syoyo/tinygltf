/-
  T5: the scalar field parsers `tg3__parse_int`, `tg3__parse_uint64`,
  `tg3__parse_double` and `tg3__parse_bool` against `FromJson.field`.
-/
import GlTF.C.Proofs.T5Lookup
import GlTF.C.Proofs.ErrAt

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Memory after an error has been recorded in the parse context at `cb + cq`
    (`ctx->has_error = 1`). -/
def withError (m : Mem) (cb cq : Nat) (cblk : Block) : Mem :=
  m.upd cb (splice cblk (cq + 284) (encodeLE 4 1))

/-- Outcome of a field parser: it returns 0 exactly when an error was recorded,
    leaves the output alone when the optional member is missing, and otherwise
    stores the `w`-byte value. Nothing else in memory changes. -/
def FieldPost (m : Mem) (cb cq : Nat) (cblk : Block) (q qo w : Nat) (qblk : Block)
    (res : FieldRes Nat) (r : Val) (m' : Mem) : Prop :=
  match res with
  | .error => r = boolVal false ∧ m' = withError m cb cq cblk
  | .absent => r = boolVal true ∧ m' = m
  | .value n => r = boolVal true ∧ m' = m.upd q (splice qblk qo (encodeLE w n))

def fRet0 : Stmt := .ret (some (.const (.int IntTy.i32 0)))
def fRet1 : Stmt := .ret (some (.const (.int IntTy.i32 1)))

/-- `TG3__CTX_ERRORF(ctx, code, parent, fmt, key); return 0;` -/
def errS (code fmt : Nat) : Stmt :=
  .seq (.seq (.store (.int IntTy.i32) (.field (.var 0) 284) (.const (.int IntTy.i32 1)))
    (.sink [(.load .ptr (.field (.var 0) 8)), (.load .ptr (.field (.var 0) 0)),
      (.cast IntTy.u32 (.const (.int IntTy.i32 2))), (.cast IntTy.u32 (.const (.int IntTy.i32 code))),
      (.var 5), (.const (.ptr 4096 fmt)), (.var 2)])) fRet0

private theorem load_ptr_ok {lc : Locals} {m : Mem} {ro : Bool} {e : Expr} {b q : Nat} {blk : Block}
    (he : EvE Gen.prog ⟨lc, m, ro⟩ e (.ptr b q)) (hm : m b = some blk) (h : q + 8 ≤ blk.length) :
    ∃ v, EvE Gen.prog ⟨lc, m, ro⟩ (.load .ptr e) v :=
  ⟨_, EvE.load he (by simp only [load, readBytes, hm, Ty.size, h, if_true, Res.bind_eq, Res.bind_ok]; rfl)⟩

/-- The locals a field parser runs with after the lookup. -/
structure FLoc (lc : Locals) (cb cq q qo : Nat) (kv par : Val) : Prop where
  h0 : lc 0 = some (.ptr cb cq)
  h2 : lc 2 = some kv
  h3 : lc 3 = some (.ptr q qo)
  h5 : lc 5 = some par

theorem errS_exs {lc : Locals} {m : Mem} {cb cq q qo : Nat} {kv par : Val} {cblk : Block}
    (hl : FLoc lc cb cq q qo kv par) (hc : m cb = some cblk) (hcl : cq + 288 ≤ cblk.length) (her : ErrAt cblk (cq + 8))
    (code fmt : Nat) :
    ExS Gen.prog ⟨lc, m, false⟩ (errS code fmt) (.ret (some (boolVal false)))
      ⟨lc, withError m cb cq cblk, false⟩ := by
  have hlen : (splice cblk (cq + 284) (encodeLE 4 1)).length = cblk.length := by
    rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]
  have hst : store m (.int IntTy.i32) (.ptr cb (cq + 284)) (.int IntTy.i32 1) =
      .ok (withError m cb cq cblk) := by
    have hl' : cq + 284 + (encodeLE 4 1).length ≤ cblk.length := by rw [encodeLE_length]; omega
    simp only [store, if_true, show IntTy.i32.bytes = 4 from rfl, writeBytes, hc, hl']; rfl
  have hm' : withError m cb cq cblk cb = some (splice cblk (cq + 284) (encodeLE 4 1)) := by
    simp [withError, Mem.upd]
  obtain ⟨v1, h1⟩ := load_ptr_ok (ro := false) (lc := lc)
    (evFieldVar (o := 8) hl.h0 hm' (by omega)) hm' (by omega)
  obtain ⟨v2, h2⟩ := load_ptr_ok (ro := false) (lc := lc)
    (evFieldVar (o := 0) hl.h0 hm' (by omega)) hm' (by omega)
  obtain ⟨v3, h3, h4⟩ := (her.congr (c' := splice cblk (cq + 284) (encodeLE 4 1)) hlen fun i _ _ => by
    rw [splice_getElem? _ _ _ (by rw [encodeLE_length]; omega), if_pos (by omega)]).ev (rr := false) hl.h0 hm'
  obtain rfl := h1.det h3
  have hv := EvArgs.cons h1 (EvArgs.cons h2 (EvArgs.cons (EvE.cast (t := IntTy.u32) (EvE.const (.int IntTy.i32 2)) rfl)
      (EvArgs.cons (EvE.cast (t := IntTy.u32) (EvE.const (.int IntTy.i32 code)) rfl) (EvArgs.cons (EvE.var hl.h5)
        (EvArgs.cons (EvE.const (.ptr 4096 fmt)) (EvArgs.cons (EvE.var hl.h2) EvArgs.nil))))))
  exact ExS.seq (ExS.seq (ExS.store (evFieldVar hl.h0 hc (by omega)) (EvE.const _) rfl hst)
    (ExS.sink hv rfl (hv.sinkOk ⟨rfl, rfl⟩ h3 h4)))
    (ExS.ret (EvE.const _))

private def fieldBody (tail : Stmt) : Stmt :=
  .seq (.set 6 (.call 126 [(.var 1), (.var 2)]))
    (.seq (.ite (.un .lnot IntTy.i32 (.var 6)) (.seq (.ite (.var 4) (errS 12 3875) .skip) fRet1) .skip)
      tail)

/-- Assumptions shared by the field parsers: a value tree `ov` at `op`, a
    non-empty key, a 288-byte parse context, and a `w`-byte output. -/
structure FieldPre (m : Mem) (cb cq : Nat) (cblk : Block) (op kp : Val) (ov : Value) (key : Bytes)
    (q qo w : Nat) (qblk : Block) : Prop where
  ctx : m cb = some cblk
  ctxLen : cq + 288 ≤ cblk.length
  ctxErr : ErrAt cblk (cq + 8)
  val : OptValAt m op (some ov)
  keyAt : KeyAt m kp key
  keyNe : key ≠ []
  keyLen : key.length < 18446744073709551616
  out : m q = some qblk
  outLen : qo + w ≤ qblk.length
  /-- The member found is a representable number, if it is a number. -/
  fits : ∀ v ∈ get? ov key, NumFits v

private theorem field_exs {m : Mem} {cb cq q qo w : Nat} {cblk qblk : Block} {op kp par : Val}
    {ov : Value} {key : Bytes} {req : Bool} {tail : Stmt} {conv : Value → Option Nat}
    (h : FieldPre m cb cq cblk op kp ov key q qo w qblk)
    (htail : ∀ (lc : Locals) (p : Val) (v : Value), FLoc lc cb cq q qo kp par → lc 6 = some p →
      OptValAt m p (some v) → NumFits v →
      ∃ r s', ExS Gen.prog ⟨lc, m, false⟩ tail (.ret (some r)) s' ∧
        FieldPost m cb cq cblk q qo w qblk
          (match conv v with | none => .error | some a => .value a) r s'.mem) :
    ∃ r s', ExS Gen.prog ⟨frameLocals [0, 1, 2, 3, 4, 5]
        [.ptr cb cq, op, kp, .ptr q qo, boolVal req, par], m, false⟩ (fieldBody tail)
        (.ret (some r)) s' ∧
      FieldPost m cb cq cblk q qo w qblk (field conv ov key req) r s'.mem := by
  generalize hlc : frameLocals [0, 1, 2, 3, 4, 5]
    [.ptr cb cq, op, kp, .ptr q qo, boolVal req, par] = lc
  have h1 : lc 1 = some op := by rw [← hlc]; rfl
  have h2 : lc 2 = some kp := by rw [← hlc]; rfl
  obtain ⟨p, hp, hpv⟩ := json_get_ev (s := ⟨lc, m, false⟩) (EvE.var h1) (EvE.var h2) h.val h.keyAt
    h.keyNe h.keyLen
  have hloc : FLoc (lc.upd 6 p) cb cq q qo kp par := by
    subst hlc; exact ⟨rfl, rfl, rfl, rfl⟩
  have h4 : (lc.upd 6 p) 4 = some (boolVal req) := by subst hlc; rfl
  have h6 : (lc.upd 6 p) 6 = some p := by simp [Locals.upd]
  have g1 := ExS.set (i := 6) hp
  simp only [Option.bind_some] at hpv
  unfold field
  cases hg : get? ov key with
  | none =>
    rw [hg] at hpv
    obtain rfl : p = .null := hpv
    have hn := evLnotNull (EvE.var (p := Gen.prog) (i := 6) (s := ⟨lc.upd 6 .null, m, false⟩) h6)
    cases req with
    | true =>
      exact ⟨_, _, ExS.seq g1 (ExS.seq_ret (ExS.ite (bc := true) hn rfl (ExS.seq_ret
        (ExS.ite (bc := true) (EvE.var h4) rfl (errS_exs hloc h.ctx h.ctxLen h.ctxErr 12 3875))))), rfl, rfl⟩
    | false =>
      exact ⟨_, _, ExS.seq g1 (ExS.seq_ret (ExS.ite (bc := true) hn rfl (ExS.seq
        (ExS.ite (bc := false) (EvE.var h4) rfl ExS.skip) (ExS.ret (EvE.const _))))), rfl, rfl⟩
  | some v =>
    rw [hg] at hpv
    obtain ⟨r, s', hx, hr⟩ := htail _ p v hloc h6 hpv (h.fits v (by rw [hg]; rfl))
    obtain ⟨b, o, ids, hpe, hv⟩ := hpv
    have hn : EvE Gen.prog ⟨lc.upd 6 p, m, false⟩ (.un .lnot IntTy.i32 (.var 6)) (boolVal false) :=
      evLnotPtr (EvE.var (h6.trans (by rw [hpe])))
    refine ⟨r, s', ExS.seq g1 (ExS.seq (ExS.ite (bc := false) hn rfl ExS.skip) hx), ?_⟩
    cases hc : conv v <;> simpa only [hc] using hr

/-- `if (!tg3__json_is_number(it)) { error; return 0; }` -/
private def numGuard : Stmt :=
  .ite (.un .lnot IntTy.i32 (.call 116 [(.var 6)])) (errS 11 3903) .skip

private theorem numGuard_ev {lc : Locals} {m : Mem} {p : Val} {v : Value}
    (h6 : lc 6 = some p) (hv : OptValAt m p (some v)) :
    EvE Gen.prog ⟨lc, m, false⟩ (.un .lnot IntTy.i32 (.call 116 [(.var 6)])) (boolVal (!isNumV v)) := by
  have := ev_lnot (is_number_ev (s := ⟨lc, m, false⟩) (EvE.var h6) hv)
  simpa using this

/-! ### Integers -/

private def intTail (fid fmt : Nat) : Stmt :=
  .seq numGuard (.seq (.call (some 7) fid [(.var 6), (.var 3)])
    (.seq (.ite (.un .lnot IntTy.i32 (.var 7)) (errS 11 fmt) .skip) fRet1))

private theorem intTail_exs {m : Mem} {cb cq q qo w fid fmt : Nat} {cblk qblk : Block}
    {conv : Value → Option Nat} {fn : Func} (hf : Gen.prog fid = some fn) (hp : fn.params = [0, 1])
    (hc : m cb = some cblk) (hcl : cq + 288 ≤ cblk.length) (her : ErrAt cblk (cq + 8))
    (hnot : ∀ v, isNumV v = false → conv v = none)
    (hfn : ∀ p v, OptValAt m p (some v) → NumFits v →
      ∃ r s', ExS Gen.prog ⟨frameLocals [0, 1] [p, .ptr q qo], m, false⟩ fn.body (.ret (some r)) s' ∧
        NarrowPost m q qo w qblk (conv v) r s'.mem)
    (lc : Locals) (p par kp : Val) (v : Value) (hloc : FLoc lc cb cq q qo kp par)
    (h6 : lc 6 = some p) (hv : OptValAt m p (some v)) (hfit : NumFits v) :
    ∃ r s', ExS Gen.prog ⟨lc, m, false⟩ (intTail fid fmt) (.ret (some r)) s' ∧
      FieldPost m cb cq cblk q qo w qblk
        (match conv v with | none => .error | some a => .value a) r s'.mem := by
  have hg := numGuard_ev h6 hv
  cases hn : isNumV v with
  | false =>
    rw [hn] at hg
    rw [hnot v hn]
    exact ⟨_, _, ExS.seq_ret (ExS.ite (bc := true) hg rfl (errS_exs hloc hc hcl her 11 3903)), rfl, rfl⟩
  | true =>
    rw [hn] at hg
    obtain ⟨r, s', hx, hr⟩ := hfn p v hv hfit
    have g1 := ExS.ite (p := Gen.prog) (a := errS 11 3903) (b := .skip) (bc := false) hg rfl ExS.skip
    have g2 := ExS.call_dst (d := 7) (s := ⟨lc, m, false⟩)
      (EvArgs.cons (EvE.var h6) (EvArgs.cons (EvE.var hloc.h3) EvArgs.nil)) hf (by rw [hp]; rfl)
      (by rw [hp]; exact hx)
    have hl' : FLoc (lc.upd 7 r) cb cq q qo kp par := by
      obtain ⟨a, b, c, d⟩ := hloc
      exact ⟨by simpa [Locals.upd] using a, by simpa [Locals.upd] using b,
        by simpa [Locals.upd] using c, by simpa [Locals.upd] using d⟩
    have h7 : (lc.upd 7 r) 7 = some r := by simp [Locals.upd]
    cases hcv : conv v with
    | none =>
      rw [hcv] at hr
      obtain ⟨hr1, hr2⟩ := hr
      rw [hr2] at g2
      refine ⟨_, _, ExS.seq g1 (ExS.seq g2 (ExS.seq_ret (ExS.ite (bc := true)
        (ev_lnot (x := false) (EvE.var (by rw [← hr1]; exact h7))) rfl
        (errS_exs hl' hc hcl her 11 fmt)))), rfl, rfl⟩
    | some a =>
      rw [hcv] at hr
      obtain ⟨hr1, hr2⟩ := hr
      refine ⟨_, _, ExS.seq g1 (ExS.seq g2 (ExS.seq (ExS.ite (bc := false)
        (ev_lnot (x := true) (EvE.var (by rw [← hr1]; exact h7))) rfl ExS.skip)
        (ExS.ret (EvE.const _)))), rfl, hr2⟩

/-- **`tg3__parse_int` refines the specification.** -/
theorem parse_int_exs {m : Mem} {cb cq q qo : Nat} {cblk qblk : Block} {op kp par : Val}
    {ov : Value} {key : Bytes} {req : Bool}
    (h : FieldPre m cb cq cblk op kp ov key q qo 4 qblk) :
    ∃ r s', ExS Gen.prog ⟨frameLocals Gen.tg3__parse_int.params
        [.ptr cb cq, op, kp, .ptr q qo, boolVal req, par], m, false⟩ Gen.tg3__parse_int.body
        (.ret (some r)) s' ∧
      FieldPost m cb cq cblk q qo 4 qblk
        (field (fun v => (toInt32? v).map IntTy.i32.wrap) ov key req) r s'.mem :=
  field_exs (tail := intTail 117 3931) h (intTail_exs (fn := Gen.tg3__json_number_to_int32) rfl rfl
    h.ctx h.ctxLen h.ctxErr (by intro v hv; cases v <;> first | rfl | simp [isNumV] at hv)
    (fun p v hv hf => number_to_int32_exs hv (by simpa using hf) h.out h.outLen) · · par kp ·)

/-- **`tg3__parse_uint64` refines the specification.** -/
theorem parse_uint64_exs {m : Mem} {cb cq q qo : Nat} {cblk qblk : Block} {op kp par : Val}
    {ov : Value} {key : Bytes} {req : Bool}
    (h : FieldPre m cb cq cblk op kp ov key q qo 8 qblk) :
    ∃ r s', ExS Gen.prog ⟨frameLocals Gen.tg3__parse_uint64.params
        [.ptr cb cq, op, kp, .ptr q qo, boolVal req, par], m, false⟩ Gen.tg3__parse_uint64.body
        (.ret (some r)) s' ∧
      FieldPost m cb cq cblk q qo 8 qblk (field toUInt64? ov key req) r s'.mem :=
  field_exs (tail := intTail 118 3979) h (intTail_exs (fn := Gen.tg3__json_number_to_uint64) rfl rfl
    h.ctx h.ctxLen h.ctxErr (by intro v hv; cases v <;> first | rfl | simp [isNumV] at hv)
    (fun p v hv hf => number_to_uint64_exs hv (by simpa using hf) h.out h.outLen) · · par kp ·)

/-! ### Doubles and booleans -/

/-- **`tg3__parse_double` refines the specification.** -/
theorem parse_double_exs {m : Mem} {cb cq q qo : Nat} {cblk qblk : Block} {op kp par : Val}
    {ov : Value} {key : Bytes} {req : Bool}
    (h : FieldPre m cb cq cblk op kp ov key q qo 8 qblk) :
    ∃ r s', ExS Gen.prog ⟨frameLocals Gen.tg3__parse_double.params
        [.ptr cb cq, op, kp, .ptr q qo, boolVal req, par], m, false⟩ Gen.tg3__parse_double.body
        (.ret (some r)) s' ∧
      FieldPost m cb cq cblk q qo 8 qblk
        (field (fun v => (toDouble? v).map b64Bits) ov key req) r s'.mem := by
  refine field_exs (tail := .seq numGuard (.seq (.store .f64 (.var 3) (.call 119 [(.var 6)])) fRet1))
    h ?_
  intro lc p v hloc h6 hv hfit
  have hg := numGuard_ev h6 hv
  cases hn : isNumV v with
  | false =>
    rw [hn] at hg
    have : toDouble? v = none := by cases v <;> first | rfl | simp [isNumV] at hn
    simp only [this, Option.map_none]
    exact ⟨_, _, ExS.seq_ret (ExS.ite (bc := true) hg rfl
      (errS_exs hloc h.ctx h.ctxLen h.ctxErr 11 3903)), rfl, rfl⟩
  | true =>
    rw [hn] at hg
    have hd := number_to_double_ev (s := ⟨lc, m, false⟩) (EvE.var h6) hv (by simpa using hfit)
    simp only [Option.map_some, Option.getD_some] at hd
    have hs : toDouble? v = some (toDouble v) := by
      cases v <;> first | rfl | simp [isNumV] at hn
    generalize hbits : b64Bits (toDouble v) = n at hd
    have hst : store m .f64 (.ptr q qo) (.f64 n) = .ok (m.upd q (splice qblk qo (encodeLE 8 n))) := by
      have hl' : qo + (encodeLE 8 n).length ≤ qblk.length := by
        rw [encodeLE_length]; exact h.outLen
      simp only [store, writeBytes, h.out, hl', if_true]; rfl
    simp only [hs, Option.map_some]
    rw [hbits]
    exact ⟨_, _, ExS.seq (ExS.ite (bc := false) hg rfl ExS.skip)
      (ExS.seq (ExS.store (EvE.var hloc.h3) hd rfl hst) (ExS.ret (EvE.const _))), rfl, rfl⟩

/-- **`tg3__parse_bool` refines the specification.** -/
theorem parse_bool_exs {m : Mem} {cb cq q qo : Nat} {cblk qblk : Block} {op kp par : Val}
    {ov : Value} {key : Bytes} {req : Bool}
    (h : FieldPre m cb cq cblk op kp ov key q qo 4 qblk) :
    ∃ r s', ExS Gen.prog ⟨frameLocals Gen.tg3__parse_bool.params
        [.ptr cb cq, op, kp, .ptr q qo, boolVal req, par], m, false⟩ Gen.tg3__parse_bool.body
        (.ret (some r)) s' ∧
      FieldPost m cb cq cblk q qo 4 qblk
        (field (fun v => (toBool? v).map fun b => if b then 1 else 0) ov key req) r s'.mem := by
  refine field_exs (tail := .seq (.ite (.bin .ne (some IntTy.u32)
      (.cast IntTy.u32 (.load (.int IntTy.u32) (.field (.var 6) 0)))
      (.cast IntTy.u32 (.const (.int IntTy.i32 1)))) (errS 11 4028) .skip)
    (.seq (.store (.int IntTy.i32) (.var 3) (.cond (.load (.int IntTy.i32) (.field (.field (.var 6) 8) 0))
      (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0)))) fRet1)) h ?_
  intro lc p v hloc h6 hv hfit
  obtain ⟨b, o, ids, rfl, hv⟩ := hv
  obtain ⟨blk, hm, hlen, hf⟩ := valAt_type hv
  have ht := EvE.bin (EvE.cast (evLoadU32Fld (ro := false) (evFieldVar (o := 0) h6 hm (by omega)) hm hf)
    (vfree_cast_u32_self _ hf.2.2)) (EvE.cast (EvE.const (.int IntTy.i32 1))
      (vfree_cast_u32_i32 1 (by omega))) (evalBin_ne_u32 _ 1 hf.2.2 (by omega))
  by_cases hb : valTypeCode v = 1
  · cases v with
    | bool x =>
      cases hv with
      | bool hm' _ hlen' _ hf8 =>
        have hx : EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.i32) (.field (.field (.var 6) 8) 0))
            (.int IntTy.i32 (if x then 1 else 0)) := by
          refine evLoadI32Fld (EvE.field (evFieldVar (o := 8) h6 hm' (by omega)) ?_) hm' hf8
          simp only [ptrAddN, hm', Nat.add_zero]
          rw [if_pos (by omega)]
        have hst : store m (.int IntTy.i32) (.ptr q qo) (.int IntTy.i32 (if x then 1 else 0)) =
            .ok (m.upd q (splice qblk qo (encodeLE 4 (if x then 1 else 0)))) := by
          have hl' : qo + (encodeLE 4 (if x then 1 else 0)).length ≤ qblk.length := by
            rw [encodeLE_length]; exact h.outLen
          simp only [store, if_true, show IntTy.i32.bytes = 4 from rfl, writeBytes, h.out, hl']; rfl
        have hcond : EvE Gen.prog ⟨lc, m, false⟩
            (.cond (.load (.int IntTy.i32) (.field (.field (.var 6) 8) 0))
              (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0)))
            (.int IntTy.i32 (if x then 1 else 0)) := by
          cases x
          · exact EvE.cond (bc := false) hx rfl (EvE.const _)
          · exact EvE.cond (bc := true) hx rfl (EvE.const _)
        exact ⟨_, _, ExS.seq (ExS.ite (bc := false) (by simpa [valTypeCode] using ht) rfl ExS.skip)
          (ExS.seq (ExS.store (EvE.var hloc.h3) hcond rfl hst) (ExS.ret (EvE.const _))), rfl, rfl⟩
    | _ => simp [valTypeCode] at hb
  · have : toBool? v = none := by cases v <;> first | rfl | simp [valTypeCode] at hb
    simp only [this, Option.map_none]
    exact ⟨_, _, ExS.seq_ret (ExS.ite (bc := true) (by simpa [hb] using ht) rfl
      (errS_exs hloc h.ctx h.ctxLen h.ctxErr 11 4028)), rfl, rfl⟩

end GlTF.C.Proofs
