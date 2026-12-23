/-
  T5: stores and scalar member parsers as steps of the model builder.
-/
import GlTF.C.Proofs.T5Frame
import GlTF.FromJsonModel

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace World
variable {w : World}

/-! ### Stores -/

/-- Writing inside an output region. -/
theorem St.write {m : Mem} {A : Arena} {c : Block} {q qo n d : Nat} {bs : Block} (S : w.St m A c)
    (O : w.Out m A q qo n) (hd : qo ≤ d) (hw : d + bs.length ≤ qo + n) (hne : bs ≠ []) :
    ∃ blk, m q = some blk ∧ d + bs.length ≤ blk.length ∧
      w.To m A c (m.upd q (splice blk d bs)) A c (Reg q d bs.length) ∧
      At (m.upd q (splice blk d bs)) q d bs := by
  obtain ⟨blk, hb⟩ := O.ex
  have hl : d + bs.length ≤ blk.length := by have := hb.len; omega
  obtain ⟨E1, _, S1⟩ := S.env.write (hb.sub hd hw) (Nat.le_refl _) (Nat.le_refl _) hne
  exact ⟨blk, hb.mem, hl, S.next E1 (CtxTo.refl c) S.inv S1 (O.sub hd hw).regJ, at_splice hl⟩

/-- The bytes just written stay as long as later steps leave the region alone. -/
theorem Out.holds {m m' : Mem} {A A' : Arena} {c c' : Block} {R : Nat → Nat → Prop}
    {q qo n d : Nat} {bs : Bytes} (O : w.Out m A q qo n) (hs : w.To m A c m' A' c' R)
    (h : At m' q d bs) (hd : qo ≤ d) (hw : d + bs.length ≤ qo + n)
    (hne : 0 < bs.length := by first | (simp; done) | (simp; omega) | omega) :
    Holds w.ap w.cb m' A' (Rest m A q qo n) (At · q d bs) := by
  have O' := O.next hs
  exact Holds.at h O.own (fun i h1 h2 => (O'.old (i := i) (by omega) (by omega)).2)
    (fun i h1 h2 h => h.2 ⟨rfl, by omega, by omega⟩) hne

theorem enc_ne {k v : Nat} (h : 0 < k) : encodeLE k v ≠ [] := by
  intro e; have := encodeLE_length k v; rw [e] at this; simp at this; omega

/-- A store of a scalar or pointer whose bytes are `encodeLE k v`. -/
theorem store_step {m : Mem} {A : Arena} {c : Block} {q qo k v : Nat} {lc : Locals} {ty : Ty}
    {pE vE : Expr} {x : Val} (S : w.St m A c) (O : w.Out m A q qo k) (hk : 0 < k)
    (hp : EvE Gen.prog ⟨lc, m, false⟩ pE (.ptr q qo)) (hv : EvE Gen.prog ⟨lc, m, false⟩ vE x)
    (hst : ∀ blk, m q = some blk → qo + k ≤ blk.length →
      store m ty (.ptr q qo) x = .ok (m.upd q (splice blk qo (encodeLE k v)))) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.store ty pE vE) .normal ⟨lc, m', false⟩ ∧
      w.To m A c m' A c (Reg q qo k) ∧ At m' q qo (encodeLE k v) := by
  obtain ⟨blk, h1, h2, h3, h4⟩ := S.write (bs := encodeLE k v) O (Nat.le_refl _) (by simp)
    (enc_ne hk)
  rw [encodeLE_length] at h2 h3
  exact ⟨_, ExS.store hp hv rfl (hst blk h1 h2), h3, h4⟩

theorem store_i32 {m : Mem} {A : Arena} {c : Block} {q qo v : Nat} {lc : Locals} {pE vE : Expr}
    (S : w.St m A c) (O : w.Out m A q qo 4)
    (hp : EvE Gen.prog ⟨lc, m, false⟩ pE (.ptr q qo))
    (hv : EvE Gen.prog ⟨lc, m, false⟩ vE (.int IntTy.i32 v)) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.store (.int IntTy.i32) pE vE) .normal ⟨lc, m', false⟩ ∧
      w.To m A c m' A c (Reg q qo 4) ∧ At m' q qo (encodeLE 4 v) :=
  store_step S O (by omega) hp hv fun blk h1 h2 => store_int m q qo blk h1 IntTy.i32 v h2

theorem store_u32 {m : Mem} {A : Arena} {c : Block} {q qo v : Nat} {lc : Locals} {pE vE : Expr}
    (S : w.St m A c) (O : w.Out m A q qo 4)
    (hp : EvE Gen.prog ⟨lc, m, false⟩ pE (.ptr q qo))
    (hv : EvE Gen.prog ⟨lc, m, false⟩ vE (.int IntTy.u32 v)) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.store (.int IntTy.u32) pE vE) .normal ⟨lc, m', false⟩ ∧
      w.To m A c m' A c (Reg q qo 4) ∧ At m' q qo (encodeLE 4 v) :=
  store_step S O (by omega) hp hv fun blk h1 h2 => store_int m q qo blk h1 IntTy.u32 v h2

theorem store_u64 {m : Mem} {A : Arena} {c : Block} {q qo v : Nat} {lc : Locals} {pE vE : Expr}
    (S : w.St m A c) (O : w.Out m A q qo 8)
    (hp : EvE Gen.prog ⟨lc, m, false⟩ pE (.ptr q qo))
    (hv : EvE Gen.prog ⟨lc, m, false⟩ vE (.int IntTy.u64 v)) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.store (.int IntTy.u64) pE vE) .normal ⟨lc, m', false⟩ ∧
      w.To m A c m' A c (Reg q qo 8) ∧ At m' q qo (encodeLE 8 v) :=
  store_step S O (by omega) hp hv fun blk h1 h2 => store_int m q qo blk h1 IntTy.u64 v h2

theorem store_f64 {m : Mem} {A : Arena} {c : Block} {q qo v : Nat} {lc : Locals} {pE vE : Expr}
    (S : w.St m A c) (O : w.Out m A q qo 8)
    (hp : EvE Gen.prog ⟨lc, m, false⟩ pE (.ptr q qo))
    (hv : EvE Gen.prog ⟨lc, m, false⟩ vE (.f64 v)) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.store .f64 pE vE) .normal ⟨lc, m', false⟩ ∧
      w.To m A c m' A c (Reg q qo 8) ∧ At m' q qo (encodeLE 8 v) :=
  store_step S O (by omega) hp hv fun blk h1 h2 => by
    have hl' : qo + (encodeLE 8 v).length ≤ blk.length := by rw [encodeLE_length]; exact h2
    simp only [store, writeBytes, h1, hl', if_true]; rfl

theorem store_p {m : Mem} {A : Arena} {c : Block} {q qo : Nat} {v : Val} {lc : Locals}
    {pE vE : Expr} (S : w.St m A c) (O : w.Out m A q qo 8)
    (hp : EvE Gen.prog ⟨lc, m, false⟩ pE (.ptr q qo)) (hv : EvE Gen.prog ⟨lc, m, false⟩ vE v) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.store .ptr pE vE) .normal ⟨lc, m', false⟩ ∧
      w.To m A c m' A c (Reg q qo 8) ∧ At m' q qo (encodeLE 8 (ptrPack v)) :=
  store_step S O (by omega) hp hv fun blk h1 h2 => store_ptr_fld h1 h2 v

/-! ### Scalar members -/

theorem field_map {α β : Type} (f : α → β) (conv : Value → Option α) (o : Value) (key : Bytes)
    (req : Bool) : field (fun v => (conv v).map f) o key req = (field conv o key req).map f := by
  unfold field
  cases get? o key with
  | none => cases req <;> rfl
  | some v => cases h : conv v <;> simp [h, FieldRes.map]

theorem field_congr {α : Type} {conv conv' : Value → Option α} {o : Value} {key : Bytes}
    (h : ∀ v, get? o key = some v → conv v = conv' v) (req : Bool) :
    field conv o key req = field conv' o key req := by
  unfold field
  cases hg : get? o key with
  | none => rfl
  | some v => simp only [h v hg]

/-- Scalar representation: `x` is stored as the `n` bytes `encodeLE n (enc x)`. -/
def Sc {α : Type} (n : Nat) (enc : α → Nat) (q qo : Nat) (x : α) (m : Mem) : Prop :=
  At m q qo (encodeLE n (enc x))

theorem scalar_res {α : Type} {m m' : Mem} {A : Arena} {c qblk : Block} {q qo n : Nat}
    {enc : α → Nat} {conv : Value → Option α} {conv0 : Value → Option Nat} {ov : Value} {key : String}
    {req : Bool} {d : α} {r : Val} (S : w.St m A c) (O : w.Out m A q qo n) (hn : 0 < n)
    (hq : m q = some qblk) (hd : Sc n enc q qo d m)
    (hc : ∀ v, get? ov (str key) = some v → conv0 v = (conv v).map enc)
    (h : FieldPost m w.cb 0 c q qo n qblk (field conv0 ov (str key) req) r m') :
    w.Res m A c m' q qo n (Sc n enc) (memb conv ov key req d) := by
  have hlen : (encodeLE n (enc d)).length = n := encodeLE_length _ _
  rw [field_congr hc, field_map] at h
  unfold memb
  cases hf : field conv ov (str key) req with
  | error =>
    rw [hf] at h
    obtain ⟨_, rfl⟩ := h
    have hE := CtxTo.setErr S.env.ctxLen
    obtain ⟨E', S'⟩ := S.env.setCtx hE.1 (Reg q qo n)
    have T := S.next E' hE.1 (fun _ => hE.2) S' O.regJ
    have hqc : q ≠ w.cb := fun e => O.own (Or.inr (Or.inr (Or.inl e)))
    refine ⟨A, _, d, by simpa [withError] using T, O.holds (by simpa [withError] using T) ?_
      (Nat.le_refl _) (by omega), fun h => absurd hE.2 h⟩
    obtain ⟨b, h1, h2⟩ := hd
    exact ⟨b, by simp [withError, Mem.upd, hqc, h1], h2⟩
  | absent =>
    rw [hf] at h
    obtain ⟨_, rfl⟩ := h
    have T := S.refl (Reg q qo n)
    exact ⟨A, c, d, T, O.holds T hd (Nat.le_refl _) (by omega), fun _ => rfl⟩
  | value a =>
    rw [hf] at h
    obtain ⟨_, rfl⟩ := h
    obtain ⟨blk, h1, h2, h3, h4⟩ := S.write (bs := encodeLE n (enc a)) O (Nat.le_refl _) (by simp)
      (enc_ne hn)
    rw [hq] at h1; cases h1
    rw [encodeLE_length] at h3
    exact ⟨A, c, a, h3, O.holds h3 h4 (Nat.le_refl _) (by simp), fun _ => rfl⟩

theorem fieldPre {m : Mem} {A : Arena} {c qblk : Block} {q qo n : Nat} {op kp : Val} {ov : Value}
    {key : Bytes} (S : w.St m A c) (O : w.Out m A q qo n) (hq : m q = some qblk)
    (hv : w.JV op (some ov)) (hk : w.Key kp key) : FieldPre m w.cb 0 c op kp ov key q qo n qblk :=
  ⟨S.env.ctx, by have := S.env.ctxLen; omega, S.env.ctxErr, (hv.at S).at, hk.at S, hk.ne, hk.len, hq,
    by obtain ⟨b, hb⟩ := O.ex; have := hb.mem; rw [hq] at this; cases this; exact hb.len,
    (hv.fits ov rfl).field key⟩

abbrev I32 : Nat → Nat → Int32 → Mem → Prop := Sc 4 wrap32
abbrev U64 : Nat → Nat → UInt64 → Mem → Prop := Sc 8 UInt64.toNat
abbrev D64 : Nat → Nat → F64 → Mem → Prop := Sc 8 (fun x => x.bits.toNat)

theorem wrap32_ofInt (n : Int) : wrap32 (Int32.ofInt n) = IntTy.i32.wrap n := by
  simp only [wrap32, Int32.toBitVec_ofInt, BitVec.toNat_ofInt, IntTy.wrap, IntTy.modulus, IntTy.i32]

/-- `tg3__parse_int` as a statement whose result is discarded. -/
theorem int_call {m : Mem} {A : Arena} {c : Block} {q qo : Nat} {lc : Locals} {args : List Expr}
    {op kp par : Val} {ov : Value} {key : String} {d : Int32} {req : Bool} (S : w.St m A c)
    (O : w.Out m A q qo 4) (hd : I32 q qo d m)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0, op, kp, .ptr q qo, boolVal req, par])
    (hv : w.JV op (some ov)) (hk : w.Key kp (str key)) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none 128 args) .normal ⟨lc, m', false⟩ ∧
      w.Res m A c m' q qo 4 I32 (FromJson.int ov key d req) := by
  obtain ⟨qblk, hq⟩ : ∃ b, m q = some b := O.ex.imp fun _ h => h.mem
  obtain ⟨r, s', hx, hp⟩ := parse_int_exs (req := req) (par := par) (fieldPre S O hq hv hk)
  exact ⟨_, ExS.call_any (fn := Gen.tg3__parse_int) ha rfl rfl hx (Or.inr ⟨_, rfl⟩),
    scalar_res S O (by omega) hq hd (fun v _ => by
      cases h : toInt32? v <;> simp [h, wrap32_ofInt]) hp⟩

theorem toUInt64?_lt {v : Value} {n : Nat} (h : toUInt64? v = some n) : n < 18446744073709551616 := by
  simp only [toUInt64?, Option.map_eq_some_iff, Option.filter_eq_some_iff] at h
  obtain ⟨a, ⟨_, ha⟩, rfl⟩ := h
  simp only [decide_eq_true_eq] at ha
  omega

/-- `tg3__parse_uint64` as a statement. -/
theorem uint64_call {m : Mem} {A : Arena} {c : Block} {q qo : Nat} {lc : Locals} {args : List Expr}
    {op kp par : Val} {ov : Value} {key : String} {req : Bool} (S : w.St m A c)
    (O : w.Out m A q qo 8) (hd : U64 q qo 0 m)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0, op, kp, .ptr q qo, boolVal req, par])
    (hv : w.JV op (some ov)) (hk : w.Key kp (str key)) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none 129 args) .normal ⟨lc, m', false⟩ ∧
      w.Res m A c m' q qo 8 U64 (FromJson.uint64 ov key req) := by
  obtain ⟨qblk, hq⟩ : ∃ b, m q = some b := O.ex.imp fun _ h => h.mem
  obtain ⟨r, s', hx, hp⟩ := parse_uint64_exs (req := req) (par := par) (fieldPre S O hq hv hk)
  exact ⟨_, ExS.call_any (fn := Gen.tg3__parse_uint64) ha rfl rfl hx (Or.inr ⟨_, rfl⟩),
    scalar_res S O (by omega) hq hd (fun v _ => by
      cases h : toUInt64? v with
      | none => rfl
      | some n =>
        have := toUInt64?_lt h
        simp only [Option.map_some, Option.some.injEq, Nat.toUInt64]
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt this]) hp⟩

theorem f64_toNat {x : Binary64} (h : FitsF64 x) : (f64 x).bits.toNat = b64Bits x := by
  obtain ⟨h1, h2⟩ := h
  have : b64Bits x < 18446744073709551616 := by unfold b64Bits; split <;> omega
  show (UInt64.ofNat x.toBits).toNat = _
  rw [show x.toBits = b64Bits x from rfl, UInt64.toNat_ofNat', Nat.mod_eq_of_lt this]

theorem toDouble_fits {v : Value} (h : NumFits v) : FitsF64 (toDouble v) := by
  cases v with
  | int n =>
    simp only [toDouble]
    cases hr : roundToBinary64 n with
    | none => exact ⟨by decide, by decide⟩
    | some x =>
      have hf := (roundToBinary64_some hr).1.1
      exact ⟨Nat.lt_succ_of_lt hf.1, hf.2⟩
  | real x => exact h
  | _ => exact ⟨Nat.zero_lt_succ _, Nat.two_pow_pos _⟩

/-- `tg3__parse_double` as a statement. -/
theorem double_call {m : Mem} {A : Arena} {c : Block} {q qo : Nat} {lc : Locals} {args : List Expr}
    {op kp par : Val} {ov : Value} {key : String} {d : F64} {req : Bool} (S : w.St m A c)
    (O : w.Out m A q qo 8) (hd : D64 q qo d m)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0, op, kp, .ptr q qo, boolVal req, par])
    (hv : w.JV op (some ov)) (hk : w.Key kp (str key)) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none 130 args) .normal ⟨lc, m', false⟩ ∧
      w.Res m A c m' q qo 8 D64 (FromJson.double ov key d req) := by
  obtain ⟨qblk, hq⟩ : ∃ b, m q = some b := O.ex.imp fun _ h => h.mem
  obtain ⟨r, s', hx, hp⟩ := parse_double_exs (req := req) (par := par) (fieldPre S O hq hv hk)
  exact ⟨_, ExS.call_any (fn := Gen.tg3__parse_double) ha rfl rfl hx (Or.inr ⟨_, rfl⟩),
    scalar_res S O (by omega) hq hd (fun v hg => by
      have hf := toDouble_fits ((hv.fits ov rfl).field _ v hg)
      cases v <;> simp only [toDouble?, Option.map_some, Option.map_none, Option.some.injEq] <;>
        exact (f64_toNat hf).symm) hp⟩

/-- `tg3__parse_bool` as a statement. -/
theorem bool_call {m : Mem} {A : Arena} {c : Block} {q qo : Nat} {lc : Locals} {args : List Expr}
    {op kp par : Val} {ov : Value} {key : String} (S : w.St m A c)
    (O : w.Out m A q qo 4) (hd : I32 q qo 0 m)
    (ha : EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0, op, kp, .ptr q qo, boolVal false, par])
    (hv : w.JV op (some ov)) (hk : w.Key kp (str key)) :
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none 131 args) .normal ⟨lc, m', false⟩ ∧
      w.Res m A c m' q qo 4 I32 (FromJson.bool ov key) := by
  obtain ⟨qblk, hq⟩ : ∃ b, m q = some b := O.ex.imp fun _ h => h.mem
  obtain ⟨r, s', hx, hp⟩ := parse_bool_exs (req := false) (par := par) (fieldPre S O hq hv hk)
  exact ⟨_, ExS.call_any (fn := Gen.tg3__parse_bool) ha rfl rfl hx (Or.inr ⟨_, rfl⟩),
    scalar_res S O (by omega) hq hd (fun v _ => by
      cases h : toBool? v with
      | none => rfl
      | some b => cases b <;> rfl) hp⟩

end World
end GlTF.C.Proofs
