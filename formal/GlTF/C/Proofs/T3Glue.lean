/-
  T3 glue: refinement of `tg3__b64_decode` against `GlTF.B64.decode`,
  `decode_fits`, and the arena allocator (`GlTF.C.Proofs.T3Arena`).
-/
import GlTF.C.Proofs.T3Trim
import GlTF.C.Proofs.T3Arena

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Glb
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def b64LenZeroTest : Expr :=
  .bin .eq (some IntTy.u64) (.var 1) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))
def b64OutLenZeroStore : Stmt :=
  .store (.int IntTy.u64) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))
def b64RetNull : Stmt := .ret (some (.const .null))
def b64EmptyBranch : Stmt := .seq b64OutLenZeroStore b64RetNull
def b64AllocSize : Expr :=
  .bin .add (some IntTy.u64) (.var 5) (.cast IntTy.u64 (.const (.int IntTy.u32 1)))
def b64TrimCall : Stmt := .call (some 1) 49 [(.var 0), (.var 1)]
def b64DecodedCall : Stmt := .call (some 5) 15 [(.var 1)]
def b64AllocStmt : Stmt := .call (some 4) 70 [(.var 3), b64AllocSize]
def b64OutTest : Expr := .un .lnot IntTy.i32 (.var 4)
def b64DecodeIntoCall : Stmt :=
  .call (some 6) 16 [(.var 0), (.var 1), (.var 4), (.var 5)]
def b64StoreDecoded : Stmt := .store (.int IntTy.u64) (.var 2) (.var 6)
def b64RetOut : Stmt := .ret (some (.var 4))
def b64AfterAlloc : Stmt :=
  .seq (.ite b64OutTest b64EmptyBranch .skip)
    (.seq b64DecodeIntoCall (.seq b64StoreDecoded b64RetOut))
def b64DecodeRest : Stmt :=
  .seq b64TrimCall (.seq b64DecodedCall (.seq b64AllocStmt b64AfterAlloc))
theorem b64_decode_body_eq :
    Gen.tg3__b64_decode.body =
      .seq (.ite b64LenZeroTest b64EmptyBranch .skip) b64DecodeRest := rfl

theorem evalBin_eq_u64_lit (a c : Nat) (ha : a < 18446744073709551616)
    (hc : c < 18446744073709551616) :
    evalBin .eq (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 c)
      = .ok (boolVal (a = c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem frameLocals2_0 (a b : Val) :
    frameLocals [0, 1] [a, b] 0 = some a := by
  show (match List.idxOf? 0 [0, 1] with
    | some k => [a, b][k]? | none => none) = some a
  rfl
theorem frameLocals2_1 (a b : Val) :
    frameLocals [0, 1] [a, b] 1 = some b := by
  show (match List.idxOf? 1 [0, 1] with
    | some k => [a, b][k]? | none => none) = some b
  rfl
theorem frameLocals1_0 (a : Val) : frameLocals [0] [a] 0 = some a := by
  show (match List.idxOf? 0 [0] with | some k => [a][k]? | none => none) = some a
  rfl
theorem frameLocals4_0 (a b c d : Val) :
    frameLocals [0, 1, 2, 3] [a, b, c, d] 0 = some a := by
  show (match List.idxOf? 0 [0, 1, 2, 3] with | some k => [a,b,c,d][k]? | none => none) = some a
  rfl
theorem frameLocals4_1 (a b c d : Val) :
    frameLocals [0, 1, 2, 3] [a, b, c, d] 1 = some b := by
  show (match List.idxOf? 1 [0, 1, 2, 3] with | some k => [a,b,c,d][k]? | none => none) = some b
  rfl
theorem frameLocals4_2 (a b c d : Val) :
    frameLocals [0, 1, 2, 3] [a, b, c, d] 2 = some c := by
  show (match List.idxOf? 2 [0, 1, 2, 3] with | some k => [a,b,c,d][k]? | none => none) = some c
  rfl
theorem frameLocals4_3 (a b c d : Val) :
    frameLocals [0, 1, 2, 3] [a, b, c, d] 3 = some d := by
  show (match List.idxOf? 3 [0, 1, 2, 3] with | some k => [a,b,c,d][k]? | none => none) = some d
  rfl

/-- A u64 compare against zero for the input length. -/
theorem evalLenEqZero (loc : Locals) (m : Mem) (ro : Bool) (n : Nat)
    (h1 : loc 1 = some (.int IntTy.u64 n))
    (hn : n < 18446744073709551616) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .eq (some IntTy.u64) (.var 1)
        (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
      (boolVal (n = 0)) := by
  have hc : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
    EvE.cast (EvE.const _) evalCast_u64_i32_zero
  exact EvE.bin (EvE.var h1) hc (evalBin_eq_u64_lit n 0 hn (by decide))

theorem truthy_not_ptr (loc : Locals) (m : Mem) (ro : Bool) (b o : Nat)
    (h4 : loc 4 = some (.ptr b o)) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.un .lnot IntTy.i32 (.var 4)) (boolVal false) := by
  have hv : EvE Gen.prog ⟨loc, m, ro⟩ (.var 4) (.ptr b o) := EvE.var h4
  exact EvE.un hv (by simp [evalUn, truthy, boolVal])

theorem truthy_not_null (loc : Locals) (m : Mem) (ro : Bool)
    (h4 : loc 4 = some .null) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.un .lnot IntTy.i32 (.var 4)) (boolVal true) := by
  have hv : EvE Gen.prog ⟨loc, m, ro⟩ (.var 4) .null := EvE.var h4
  exact EvE.un hv (by simp [evalUn, truthy, boolVal])

/-- Evaluate the allocation size expression `decoded_len + 1`. -/
theorem evB64AllocSize (loc : Locals) (m : Mem) (d : Nat)
    (h5 : loc 5 = some (.int IntTy.u64 d))
    (hd : d < 18446744073709551616)
    (hd1 : d + 1 < 18446744073709551616) :
    EvE Gen.prog ⟨loc, m, false⟩ b64AllocSize (.int IntTy.u64 (d + 1)) := by
  have hc : EvE Gen.prog ⟨loc, m, false⟩
      (.cast IntTy.u64 (.const (.int IntTy.u32 1))) (.int IntTy.u64 1) :=
    EvE.cast (EvE.const _) (evalCast_u64_u32_lt 1 (by decide))
  have h := EvE.bin (EvE.var h5) hc (evalBin_add_u64_t3 d 1 hd (by decide))
  simpa [b64AllocSize, Nat.mod_eq_of_lt hd1] using h

/-- Store `0` through the `out_len` pointer. -/
theorem exs_store_out_len_zero (loc : Locals) (m : Mem) (obp oop : Nat)
    (olblk : Block) (h2 : loc 2 = some (.ptr obp oop))
    (hoblk : m obp = some olblk) (ho : oop + 8 ≤ olblk.length) :
    ExS Gen.prog ⟨loc, m, false⟩
      (.store (.int IntTy.u64) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
      .normal ⟨loc, m.upd obp (splice olblk oop (encodeLE 8 0)), false⟩ := by
  have hv : EvE Gen.prog ⟨loc, m, false⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
    EvE.cast (EvE.const _) evalCast_u64_i32_zero
  refine ExS.store (EvE.var h2) hv rfl ?_
  exact store_int m obp oop olblk hoblk IntTy.u64 0 (by simpa [IntTy.u64, IntTy.bytes] using ho)

/-- Empty input branch: return null and write `*out_len = 0`. -/
theorem b64_decode_empty_correct (loc : Locals) (m : Mem)
    (ub uo obp oop : Nat) (blk olblk : Block) (input : List UInt8)
    (h0 : loc 0 = some (.ptr ub uo))
    (h1 : loc 1 = some (.int IntTy.u64 input.length))
    (h2 : loc 2 = some (.ptr obp oop))
    (hm : m ub = some blk) (htake : List.take input.length (List.drop uo blk) = input)
    (hbound : uo + input.length ≤ blk.length)
    (hoblk : m obp = some olblk) (ho : oop + 8 ≤ olblk.length)
    (hempty : input.length = 0) :
    ∃ s', ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3__b64_decode.body
      (.ret (some .null)) s' ∧
      s' = ⟨loc, m.upd obp (splice olblk oop (encodeLE 8 0)), false⟩ := by
  have hcond : EvE Gen.prog ⟨loc, m, false⟩ b64LenZeroTest (boolVal true) := by
    have hlen0 : input.length < 18446744073709551616 := by omega
    have h := evalLenEqZero loc m false input.length h1 hlen0
    simpa [b64LenZeroTest, hempty] using h
  have hstore := exs_store_out_len_zero loc m obp oop olblk h2 hoblk ho
  have hret : ExS Gen.prog ⟨loc, m.upd obp (splice olblk oop (encodeLE 8 0)), false⟩
      b64RetNull (.ret (some .null))
      ⟨loc, m.upd obp (splice olblk oop (encodeLE 8 0)), false⟩ :=
    ExS.ret (EvE.const _)
  have hbr : ExS Gen.prog ⟨loc, m, false⟩ b64EmptyBranch (.ret (some .null))
      ⟨loc, m.upd obp (splice olblk oop (encodeLE 8 0)), false⟩ :=
    ExS.seq hstore hret
  have hite : ExS Gen.prog ⟨loc, m, false⟩
      (.ite b64LenZeroTest b64EmptyBranch .skip) (.ret (some .null))
      ⟨loc, m.upd obp (splice olblk oop (encodeLE 8 0)), false⟩ :=
    ExS.ite (a := b64EmptyBranch) (b := .skip) (bc := true) hcond
      (truthy_boolVal true) hbr
  refine ⟨_, ?_, rfl⟩
  rw [b64_decode_body_eq]
  exact ExS.seq_ret hite

/-- Prefix of the non-empty path up to (but excluding) allocation:
    trim the padding and compute the decoded length. -/
theorem b64_decode_prefix (loc : Locals) (m : Mem)
    (ub uo obp oop : Nat) (blk olblk : Block) (input : List UInt8)
    (h0 : loc 0 = some (.ptr ub uo))
    (h1 : loc 1 = some (.int IntTy.u64 input.length))
    (h2 : loc 2 = some (.ptr obp oop))
    (hm : m ub = some blk) (htake : List.take input.length (List.drop uo blk) = input)
    (hbound : uo + input.length ≤ blk.length)
    (hlen64 : input.length < 18446744073709551616)
    (hlen3 : input.length * 3 < 18446744073709551616)
    (hne : input.length ≠ 0) :
    let trim := GlTF.B64.trimLenFrom input input.length
    let d := GlTF.B64.decodedLen trim
    let l1 := loc.upd 1 (.int IntTy.u64 trim)
    let l2 := l1.upd 5 (.int IntTy.u64 d)
    (ExS Gen.prog ⟨loc, m, false⟩
      (.ite b64LenZeroTest b64EmptyBranch .skip) .normal ⟨loc, m, false⟩) ∧
    (ExS Gen.prog ⟨loc, m, false⟩
      (.call (some 1) 49 [(.var 0), (.var 1)]) .normal ⟨l1, m, false⟩) ∧
    (ExS Gen.prog ⟨l1, m, false⟩
      (.call (some 5) 15 [(.var 1)]) .normal ⟨l2, m, false⟩) := by
  intro trim d l1 l2
  -- condition false
  have hcondF : EvE Gen.prog ⟨loc, m, false⟩ b64LenZeroTest (boolVal false) := by
    have h := evalLenEqZero loc m false input.length h1 hlen64
    have hne' : (input.length = 0) = False := by simpa using hne
    simpa [b64LenZeroTest, hne'] using h
  have hite : ExS Gen.prog ⟨loc, m, false⟩
      (.ite b64LenZeroTest b64EmptyBranch .skip) .normal ⟨loc, m, false⟩ :=
    ExS.ite (a := b64EmptyBranch) (b := .skip)
      (bc := false) hcondF (truthy_boolVal false) ExS.skip
  -- trim call
  have hargsTrim : EvArgs Gen.prog ⟨loc, m, false⟩
      [.var 0, .var 1] [.ptr ub uo, .int IntTy.u64 input.length] :=
    EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h1) EvArgs.nil)
  have htrimCall : ExS Gen.prog ⟨loc, m, false⟩
      (.call (some 1) 49 [(.var 0), (.var 1)]) .normal
      ⟨l1, m, false⟩ := by
    have htparams : Gen.tg3__b64_trim_len.params = [0, 1] := rfl
    obtain ⟨sT, hT, hTm⟩ := b64_trim_len_correct
      (loc := frameLocals Gen.tg3__b64_trim_len.params
        [.ptr ub uo, .int IntTy.u64 input.length])
      (m := m) (ro := false) (ub := ub) (uo := uo) (blk := blk) (input := input)
      (h0 := by rw [htparams]; exact frameLocals2_0 (.ptr ub uo) (.int IntTy.u64 input.length))
      (h1 := by rw [htparams]; exact frameLocals2_1 (.ptr ub uo) (.int IntTy.u64 input.length))
      hm hbound htake hlen64
    have hc := ExS.call_dst (d := 1) (f := 49) (fn := Gen.tg3__b64_trim_len)
      (args := [.var 0, .var 1])
      (vs := [.ptr ub uo, .int IntTy.u64 input.length])
      (v := .int IntTy.u64 trim) hargsTrim rfl rfl hT
    simpa [l1, hTm] using hc
  -- decoded_len call
  have htrim_le : trim ≤ input.length := trimLenFrom_le input input.length
  have htrim3 : trim * 3 < 18446744073709551616 := by
    have := Nat.mul_le_mul_right 3 htrim_le
    omega
  have hdBody : ExS Gen.prog
      ⟨frameLocals Gen.tg3__b64_decoded_len.params [.int IntTy.u64 trim], m, false⟩
      Gen.tg3__b64_decoded_len.body
      (.ret (some (.int IntTy.u64 d))) _ :=
    b64_decoded_len_correct
      (loc := frameLocals Gen.tg3__b64_decoded_len.params [.int IntTy.u64 trim])
      (m := m) (n := trim)
      (h0 := by
        have hp : Gen.tg3__b64_decoded_len.params = [0] := rfl
        rw [hp]; exact frameLocals1_0 (.int IntTy.u64 trim)) htrim3
  have hargsDec : EvArgs Gen.prog ⟨l1, m, false⟩
      [.var 1] [.int IntTy.u64 trim] :=
    EvArgs.cons (EvE.var (by simp [l1, Locals.upd])) EvArgs.nil
  have hdecCall : ExS Gen.prog ⟨l1, m, false⟩
      (.call (some 5) 15 [(.var 1)]) .normal ⟨l2, m, false⟩ := by
    have hc := ExS.call_dst (d := 5) (f := 15) (fn := Gen.tg3__b64_decoded_len)
      (args := [.var 1]) (vs := [.int IntTy.u64 trim]) (v := .int IntTy.u64 d)
      hargsDec rfl rfl hdBody
    simpa [l2, d] using hc
  exact ⟨hite, htrimCall, hdecCall⟩


/-- Non-empty input: `tg3__b64_decode` allocates `d + 1` bytes from the arena
    (`Arena.alloc`), decodes into the slice and stores the decoded length
    (or `0` when the arena refuses) through `out_len`. -/
theorem b64_decode_arena (loc : Locals) (m : Mem)
    (ub uo obp oop ap : Nat) (blk olblk : Block) (input : List UInt8) (A : Arena)
    (h0 : loc 0 = some (.ptr ub uo))
    (h1 : loc 1 = some (.int IntTy.u64 input.length))
    (h2 : loc 2 = some (.ptr obp oop))
    (h3 : loc 3 = some (.ptr ap 0))
    (hA : ArenaAt m ap A)
    (hm : m ub = some blk) (htake : List.take input.length (List.drop uo blk) = input)
    (hbound : uo + input.length ≤ blk.length)
    (hlen64 : input.length < 18446744073709551616)
    (hlen3 : input.length * 3 < 18446744073709551616)
    (hne : input.length ≠ 0)
    (hoblk : m obp = some olblk) (ho : oop + 8 ≤ olblk.length)
    (hub : ub ≠ ap ∧ ub ≠ allocMetaBlockId ∧ ub ∉ ids A)
    (hob : obp ≠ ap ∧ obp ≠ allocMetaBlockId ∧ obp ∉ ids A) :
    let d := GlTF.B64.decodedLen (GlTF.B64.trimLenFrom input input.length)
    let dout := GlTF.B64.decode (GlTF.B64.trimPad input)
    let r := A.alloc (d + 1)
    ∃ lc' m', ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3__b64_decode.body
        (.ret (some (resVal r.1))) ⟨lc', m', false⟩ ∧
      ArenaAt m' ap r.2 ∧ ArenaKeep m m' A ∧
      (∀ x, x ≠ ap → x ≠ allocMetaBlockId → x ∉ ids r.2 → x ≠ obp → m' x = m x) ∧
      m' obp = some (splice olblk oop
        (encodeLE 8 (match r.1 with | none => 0 | some _ => dout.length))) ∧
      (∀ b o, r.1 = some (b, o) → ∃ ob, m' b = some ob ∧ o + dout.length ≤ ob.length ∧
        (ob.drop o).take dout.length = dout) := by
  intro d dout r
  let trim := GlTF.B64.trimLenFrom input input.length
  have hp := b64_decode_prefix loc m ub uo obp oop blk olblk input h0 h1 h2 hm htake
    hbound hlen64 hlen3 hne
  dsimp only at hp
  obtain ⟨hIte, hTrim, hDec⟩ := hp
  let l1 := loc.upd 1 (.int IntTy.u64 trim)
  let l2 := l1.upd 5 (.int IntTy.u64 d)
  have htrim_le : trim ≤ input.length := trimLenFrom_le input input.length
  have htrim3 : trim * 3 < 18446744073709551616 := by
    have := Nat.mul_le_mul_right 3 htrim_le; omega
  have hd_def : d = trim * 3 / 4 := by
    simp [d, trim, GlTF.B64.decodedLen, Nat.mod_eq_of_lt htrim3]
  have hd : d < 18446744073709551616 := by
    rw [hd_def]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) htrim3
  have hd_le_max : d ≤ 18446744073709551615 / 4 := by
    rw [hd_def]; apply Nat.div_le_div_right; omega
  have hd1 : d + 1 < 18446744073709551616 := by omega
  have l2_3 : l2 3 = some (.ptr ap 0) := by simp [l2, l1, Locals.upd, h3]
  have l2_2 : l2 2 = some (.ptr obp oop) := by simp [l2, l1, Locals.upd, h2]
  have hSize : EvE Gen.prog ⟨l2, m, false⟩ b64AllocSize (.int IntTy.u64 (d + 1)) :=
    evB64AllocSize l2 m d (by simp [l2, l1, Locals.upd]) hd hd1
  have hargs : EvArgs Gen.prog ⟨l2, m, false⟩ [.var 3, b64AllocSize]
      [.ptr ap 0, .int IntTy.u64 (d + 1)] :=
    EvArgs.cons (EvE.var l2_3) (EvArgs.cons hSize EvArgs.nil)
  obtain ⟨m1, hx1, hA1, hF1⟩ := arena_alloc_call l2 m 4 _ ap (d + 1) A hA hargs hd1
  have hub' : ub ∉ ids r.2 := alloc_foreign hA hm hub.2.2 hub.2.1
  have hob' : obp ∉ ids r.2 := alloc_foreign hA hoblk hob.2.2 hob.2.1
  have hm1_ub : m1 ub = some blk := by rw [hF1.1 ub hub.1 hub.2.1 hub']; exact hm
  have hm1_ob : m1 obp = some olblk := by rw [hF1.1 obp hob.1 hob.2.1 hob']; exact hoblk
  have hAlloc : ExS Gen.prog ⟨l2, m, false⟩ b64AllocStmt .normal
      ⟨l2.upd 4 (resVal r.1), m1, false⟩ := hx1
  have hpre : ∀ rr s', ExS Gen.prog ⟨l2.upd 4 (resVal r.1), m1, false⟩ b64AfterAlloc rr s' →
      ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3__b64_decode.body rr s' := by
    intro rr s' h
    rw [b64_decode_body_eq]
    exact ExS.seq hIte (ExS.seq hTrim (ExS.seq hDec (ExS.seq hAlloc h)))
  cases hr : r.1 with
  | none =>
    have hst : r.2 = A := alloc_none_state hr
    let lA := l2.upd 4 (resVal r.1)
    have lA4 : lA 4 = some .null := by simp [lA, Locals.upd, hr, resVal]
    have lA2 : lA 2 = some (.ptr obp oop) := by simp [lA, Locals.upd, l2_2]
    have hstore := exs_store_out_len_zero lA m1 obp oop olblk lA2 hm1_ob ho
    have hAfter : ExS Gen.prog ⟨lA, m1, false⟩ b64AfterAlloc (.ret (some .null))
        ⟨lA, m1.upd obp (splice olblk oop (encodeLE 8 0)), false⟩ := by
      unfold b64AfterAlloc
      exact ExS.seq_ret (ExS.ite (bc := true) (truthy_not_null lA m1 false lA4)
        (truthy_boolVal true) (ExS.seq hstore (ExS.ret (EvE.const _))))
    refine ⟨lA, m1.upd obp (splice olblk oop (encodeLE 8 0)), by
      simpa [resVal] using hpre _ _ hAfter, ?_, ?_, ?_, by simp [Mem.upd], fun b o h => by cases h⟩
    · rw [hst] at hA1 ⊢
      exact hA1.upd_foreign hm1_ob hob.1 hob.2.1 hob.2.2
    · refine hF1.keep.of_eq (fun B hB => ?_)
      have : B.id ≠ obp := fun e => hob.2.2 (e ▸ List.mem_map_of_mem hB)
      simp [Mem.upd, this]
    · intro x h1 h2 h3 h4
      simp only [Mem.upd, h4, if_false]
      exact hF1.1 x h1 h2 h3
  | some p =>
    obtain ⟨b, o⟩ := p
    obtain ⟨outblk, hm1_b, ho32, hob_len, -, hb_ids, hb_ap, hb_meta⟩ := alloc_region hA1 hr
    have hub_b : ub ≠ b := fun e => hub' (e ▸ hb_ids)
    have hob_b : obp ≠ b := fun e => hob' (e ▸ hb_ids)
    let lA := l2.upd 4 (.ptr b o)
    have hlA : l2.upd 4 (resVal r.1) = lA := by simp [lA, hr, resVal]
    rw [hlA] at hpre
    let tin := List.take trim input
    have htin_len : tin.length = trim := by simp [tin, Nat.min_eq_left htrim_le]
    have htin_bound : uo + tin.length ≤ blk.length := by omega
    have htin_lt : tin.length < 18446744073709551616 := by omega
    have htin_take : List.take tin.length (List.drop uo blk) = tin := by
      rw [htin_len]
      show List.take trim (List.drop uo blk) = List.take trim input
      calc List.take trim (List.drop uo blk)
          = List.take trim (List.take input.length (List.drop uo blk)) := by
            rw [List.take_take, Nat.min_eq_left htrim_le]
        _ = List.take trim input := by rw [htake]
    have htrimPad_len : (GlTF.B64.trimPad input).length = trim := by
      unfold GlTF.B64.trimPad
      rw [List.length_take]
      change min trim input.length = trim
      exact Nat.min_eq_left htrim_le
    have hfit : dout.length ≤ d := by
      have h := decode_fits input hlen3
      rw [htrimPad_len] at h
      simpa [dout, d] using h
    have htake_dout : dout.take d = dout := List.take_of_length_le hfit
    have hp4 : Gen.tg3__b64_decode_into.params = [0, 1, 2, 3] := rfl
    have hargsDecode : EvArgs Gen.prog ⟨lA, m1, false⟩
        [.var 0, .var 1, .var 4, .var 5]
        [.ptr ub uo, .int IntTy.u64 trim, .ptr b o, .int IntTy.u64 d] := by
      refine EvArgs.cons (EvE.var (by simp [lA, l2, l1, Locals.upd, h0])) ?_
      refine EvArgs.cons (EvE.var (by simp [lA, l2, l1, Locals.upd])) ?_
      refine EvArgs.cons (EvE.var (by simp [lA, l2, l1, Locals.upd])) ?_
      exact EvArgs.cons (EvE.var (by simp [lA, l2, l1, Locals.upd])) EvArgs.nil
    obtain ⟨sD, hD, hDmem, -⟩ := b64_decode_into_correct
      (loc := frameLocals Gen.tg3__b64_decode_into.params
        [.ptr ub uo, .int IntTy.u64 trim, .ptr b o, .int IntTy.u64 d])
      (m := m1) (ib := ub) (ob := b) (inOff := uo) (oo := o) (outCap := d)
      (inblk := blk) (outblk := outblk) (input := tin)
      (h0 := by rw [hp4]; exact frameLocals4_0 _ _ _ _)
      (h1 := by
        rw [hp4]
        have h := frameLocals4_1 (.ptr ub uo) (.int IntTy.u64 trim) (.ptr b o)
          (.int IntTy.u64 d)
        simpa [htin_len] using h)
      (h2 := by rw [hp4]; exact frameLocals4_2 _ _ _ _)
      (h3 := by rw [hp4]; exact frameLocals4_3 _ _ _ _)
      hm1_ub hm1_b hub_b htin_bound htin_take htin_lt hd (by omega)
    have hdout_eq : List.take d (GlTF.B64.decode tin) = dout := htake_dout
    rw [hdout_eq] at hDmem
    have hc := ExS.call_dst (d := 6) (f := 16) (fn := Gen.tg3__b64_decode_into)
      (args := [.var 0, .var 1, .var 4, .var 5])
      (vs := [.ptr ub uo, .int IntTy.u64 trim, .ptr b o, .int IntTy.u64 d])
      (v := .int IntTy.u64 (GlTF.B64.decode tin).length) hargsDecode rfl rfl hD
    let m2 : Mem := m1.upd b (splice outblk o dout)
    have hdl : (GlTF.B64.decode tin).length = dout.length := by
      have : (GlTF.B64.decode tin).length ≤ d := by
        have := congrArg List.length hdout_eq
        rw [List.length_take] at this
        have h2 : (GlTF.B64.decode tin) = dout := by
          change GlTF.B64.decode (GlTF.B64.trimPad input) = dout; rfl
        rw [h2]; exact hfit
      change (GlTF.B64.decode (GlTF.B64.trimPad input)).length = dout.length; rfl
    let l6 := lA.upd 6 (.int IntTy.u64 dout.length)
    have hc' : ExS Gen.prog ⟨lA, m1, false⟩ b64DecodeIntoCall .normal ⟨l6, m2, false⟩ := by
      have e : sD.mem = m2 := hDmem
      simpa [b64DecodeIntoCall, l6, m2, ← e, hdl] using hc
    have hm2_ob : m2 obp = some olblk := by simp [m2, Mem.upd, hob_b, hm1_ob]
    have hdlen : o + dout.length ≤ outblk.length := by omega
    let m3 := m2.upd obp (splice olblk oop (encodeLE 8 dout.length))
    have hStore : ExS Gen.prog ⟨l6, m2, false⟩ b64StoreDecoded .normal ⟨l6, m3, false⟩ := by
      unfold b64StoreDecoded
      have e2 : l6 2 = some (.ptr obp oop) := by simp [l6, lA, l2, l1, Locals.upd, h2]
      have e6 : l6 6 = some (.int IntTy.u64 dout.length) := by simp [l6, Locals.upd]
      refine ExS.store (EvE.var e2) (EvE.var e6) rfl ?_
      exact store_int m2 obp oop olblk hm2_ob IntTy.u64 dout.length
        (by simpa [IntTy.u64, IntTy.bytes] using ho)
    have hRet : ExS Gen.prog ⟨l6, m3, false⟩ b64RetOut (.ret (some (.ptr b o))) ⟨l6, m3, false⟩ :=
      ExS.ret (EvE.var (by simp [l6, lA, Locals.upd]))
    have hAfter : ExS Gen.prog ⟨lA, m1, false⟩ b64AfterAlloc (.ret (some (.ptr b o)))
        ⟨l6, m3, false⟩ := by
      unfold b64AfterAlloc
      exact ExS.seq (ExS.ite (bc := false) (truthy_not_ptr lA m1 false b o
        (by simp [lA, Locals.upd])) (truthy_boolVal false) ExS.skip)
        (ExS.seq hc' (ExS.seq hStore hRet))
    have hA2 : ArenaAt m2 ap r.2 := hA1.upd_payload hb_ids hm1_b ho32 hdlen
    have hm2_ob' : m2 obp = some olblk := hm2_ob
    refine ⟨l6, m3, by simpa [resVal] using hpre _ _ hAfter, ?_, ?_, ?_, by simp [m3, Mem.upd], ?_⟩
    · exact hA2.upd_foreign hm2_ob hob.1 hob.2.1 hob'
    · have k1 : ArenaKeep m m2 A :=
        hF1.keep.trans (ArenaKeep.splice_after hm1_b hdlen (alloc_fresh_slice hA hr))
          (fun B hB => ⟨B, hB, rfl, Nat.le_refl _⟩)
      refine k1.of_eq (fun B hB => ?_)
      have : B.id ≠ obp := fun e => hob.2.2 (e ▸ List.mem_map_of_mem hB)
      simp [m3, Mem.upd, this]
    · intro x h1 h2 h3 h4
      have hxb : x ≠ b := fun e => h3 (e ▸ hb_ids)
      simp only [m3, m2, Mem.upd, h4, hxb, if_false]
      exact hF1.1 x h1 h2 h3
    · intro b' o' h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨splice outblk o dout, by simp [m3, Mem.upd, Ne.symm hob_b, m2],
        by rw [splice_length _ _ _ hdlen]; exact hdlen, ?_⟩
      exact splice_inside outblk o dout hdlen

end GlTF.C.Proofs
