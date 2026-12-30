import GlTF.C.Proofs.T7SetString

/-! Optional and required tg3_str fields (IDs 310–311). -/
namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private def dataE : Expr := .load .ptr (.field (.var 2) 0)
private def lenE : Expr := .load (.int IntTy.u32) (.field (.var 2) 8)
private def zeroE : Expr := .cast IntTy.u32 (.const (.int IntTy.i32 0))
private def skipE : Expr := .lor (.un .lnot IntTy.i32 dataE) (.bin .eq (some IntTy.u32) lenE zeroE)

variable {m : Mem} {lc : Locals} {depth b o kb ko sb so len vb vo : Nat} {p : Val}
  {key : Bytes} {es : List (Bytes × Value)} {blk src cell : Block} {ptr : Val} {ids : List Nat}

/-- When data is null, the C code ignores the length field and the required
    serializer substitutes the empty literal. -/
structure ModelString (m : Mem) (vb vo : Nat) (cell : Block) (p : Val)
    (sb so len : Nat) (src : Block) : Prop where
  block : m vb = some cell
  data : Fld cell vo (ptrPack p)
  source : StringSource m p sb so len src
  bounds : p ≠ .null → sb < 4294967295 ∧ so < 4294967296 ∧ Fld32 cell (vo+8) len

theorem ModelString.read (h : ModelString m vb vo cell p sb so len src)
    (h2 : lc 2 = some (.ptr vb vo)) :
    EvE Gen.prog ⟨lc,m,false⟩ dataE p ∧
    (p ≠ .null → EvE Gen.prog ⟨lc,m,false⟩ lenE (.int IntTy.u32 len)) ∧
    len < 4294967296 := by
  have base := evFieldShift (lc := lc) (rr := false) (e := .var 2) (off := 0)
    (EvE.var h2) h.block (by have := h.data.1; omega)
  rcases h.source.address with e | ⟨e,_,_,hl⟩
  · subst p
    obtain ⟨hb,ho,hf⟩ := h.bounds (by simp)
    exact ⟨evLoadPtrK base h.block h.data hb ho, fun _ =>
      evLoadU32Fld (evFieldShift (EvE.var h2) h.block (by have := hf.1; omega))
        h.block hf, hf.2.2⟩
  · subst p
    exact ⟨evLoadNullAt base h.block h.data, fun hn => absurd rfl hn, by omega⟩

theorem ModelString.guard (h : ModelString m vb vo cell p sb so len src)
    (h2 : lc 2 = some (.ptr vb vo)) :
    EvE Gen.prog ⟨lc,m,false⟩ skipE (boolVal (decide (len = 0))) := by
    obtain ⟨data,readLen,small⟩ := h.read h2
    rcases h.source.address with e | ⟨e,_,_,hl⟩
    · subst p
      have cmp := EvE.bin (readLen (by simp))
        (EvE.cast (t := IntTy.u32) (EvE.const (.int IntTy.i32 0)) rfl)
        (evalBin_eq_u32 len 0 small (by decide))
      exact EvE.lor_false (evLnotPtr data) rfl cmp (truthy_boolVal _)
    · subst p
      subst len
      exact EvE.lor_true (evLnotNull data) rfl

theorem serialize_str_correct
    (stack : StackPrefix m depth) (room : depth < 65536)
    (target : SetTarget m b o kb ko key es blk ptr ids)
    (h : ModelString m vb vo cell p sb so len src)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.ptr kb ko)) (h2 : lc 2 = some (.ptr vb vo)) :
    ∃ l out r, ExS Gen.prog ⟨lc,m,false⟩ Gen.tg3__serialize_str.body
      (.ret (some r)) ⟨l,out,false⟩ ∧
      (if len = 0 then r = .int IntTy.i32 1 ∧ out = m else
        ∃ raw, out = restoreStack m raw ∧
          StringSetPost m raw r b o (stackSlot depth) key es ((src.drop so).take len)) := by
  obtain ⟨data, readLen, small⟩ := h.read h2
  have guardEv := h.guard h2
  by_cases hl : len = 0
  · simp only [ite_eq_left hl]
    rw [decide_eq_true hl] at guardEv
    exact ⟨lc,m,_,ExS.seq_ret (ExS.ite (bc := true) guardEv rfl
      (ExS.ret (EvE.const _))),rfl,rfl⟩
  · simp only [ite_eq_right hl]
    rw [decide_eq_false hl] at guardEv
    have hn : p ≠ .null := by
      rcases h.source.address with e | ⟨_,_,_,he⟩
      · simp [e]
      · contradiction
    obtain ⟨out,r,call,post⟩ := json_set_string_n_call (lc := lc) (d := 3)
      (args := [.var 0,.var 1,dataE,.cast IntTy.u64 lenE]) stack room target h.source
      (EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h1) (EvArgs.cons data
        (EvArgs.cons (EvE.cast (readLen hn) (evalCast_u64_u32 len small)) EvArgs.nil))))
    exact ⟨_,_,r,ExS.seq (ExS.ite (bc := false) guardEv rfl ExS.skip)
      (ExS.seq call (ExS.ret (EvE.var (by simp)))),out,rfl,post⟩

theorem serialize_req_str_correct
    (stack : StackPrefix m depth) (room : depth < 65536)
    (target : SetTarget m b o kb ko key es blk ptr ids)
    (h : ModelString m vb vo cell p sb so len src)
    (h0 : lc 0 = some (.ptr b o)) (h1 : lc 1 = some (.ptr kb ko)) (h2 : lc 2 = some (.ptr vb vo)) :
    ∃ l raw r, ExS Gen.prog ⟨lc,m,false⟩ Gen.tg3__serialize_req_str.body
      (.ret (some r)) ⟨l,restoreStack m raw,false⟩ ∧
      StringSetPost m raw r b o (stackSlot depth) key es ((src.drop so).take len) := by
  obtain ⟨data,_,small⟩ := h.read h2
  have choose : EvE Gen.prog ⟨lc,m,false⟩
      (.cond dataE dataE (.const (.ptr 4096 5375))) (.ptr sb so) := by
    rcases h.source.address with e | ⟨e,rfl,rfl,_⟩
    · subst p
      exact EvE.cond (bc := true) data rfl data
    · subst p
      exact EvE.cond (bc := false) data rfl (EvE.const _)
  let l := lc.upd 3 (.ptr sb so)
  obtain ⟨data',readLen,_⟩ := h.read (lc := l) (by simp [l,h2])
  have chooseLen : EvE Gen.prog ⟨l,m,false⟩ (.cond dataE lenE zeroE) (.int IntTy.u32 len) := by
    rcases h.source.address with e | ⟨e,_,_,hl⟩
    · subst p
      exact EvE.cond (bc := true) data' rfl (readLen (by simp))
    · subst p
      subst len
      exact EvE.cond (bc := false) data' rfl (EvE.cast (EvE.const _) rfl)
  have src' : StringSource m (.ptr sb so) sb so len src :=
    { h.source with address := .inl rfl }
  obtain ⟨out,r,call,post⟩ := json_set_string_n_call (lc := l.upd 4 (.int IntTy.u64 len))
    (d := 5) (args := [.var 0,.var 1,.var 3,.var 4]) stack room target src'
    (EvArgs.cons (EvE.var (by simp [l,h0])) (EvArgs.cons (EvE.var (by simp [l,h1]))
      (EvArgs.cons (EvE.var (by simp [l])) (EvArgs.cons (EvE.var (by simp)) EvArgs.nil))))
  exact ⟨_,out,r,ExS.seq (ExS.set choose) (ExS.seq
    (ExS.set (EvE.cast chooseLen (evalCast_u64_u32 len small)))
    (ExS.seq call (ExS.ret (EvE.var (by simp))))),post⟩

end GlTF.C.Proofs
