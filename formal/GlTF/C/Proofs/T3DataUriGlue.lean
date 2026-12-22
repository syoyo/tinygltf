/-
  T3 data-URI decode glue: allocation-failure contract and body shape.
-/
import GlTF.C.Proofs.T3Glue
import GlTF.DataUri

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Glb
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def firstZero (bs : Block) : Nat :=
  match bs with
  | [] => 0
  | b :: rest => if b = 0 then 0 else 1 + firstZero rest

theorem firstZero_append_zero (bs : Block) :
    firstZero (bs ++ [0]) = firstZero bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.cons_append, firstZero]
    split <;> simp [ih]

theorem firstZero_props (bs : Block) :
    (bs ++ [0])[firstZero bs]? = some 0 ∧
      ∀ i < firstZero bs, (bs ++ [0])[i]? ≠ some 0 := by
  induction bs with
  | nil => simp [firstZero]
  | cons b rest ih =>
    by_cases hb : b = 0
    · simp [firstZero, hb]
    · simp only [List.cons_append, firstZero, if_neg hb]
      constructor
      · have h := ih.1
        rw [show 1 + firstZero rest = firstZero rest + 1 from by omega,
          List.getElem?_cons_succ]
        exact h
      · intro i hi
        cases i with
        | zero => simp [hb]
        | succ j =>
          have h := ih.2 j (by omega)
          rw [List.getElem?_cons_succ]
          exact h

theorem strlenFrom_mime (mime : Block) :
    strlenFrom (mime ++ [0]) 0 = some (firstZero mime) := by
  have hp := firstZero_props mime
  have h := strlenFrom_eq_of (mime ++ [0]) (firstZero mime) 0
    (by simpa using hp.1)
    (by intro i hi; simpa using hp.2 i hi)
  simpa using h

theorem firstZero_le_length (bs : Block) : firstZero bs ≤ bs.length := by
  induction bs with
  | nil => simp [firstZero]
  | cons b rest ih =>
    by_cases hb : b = 0
    · simp [firstZero, hb]
    · simp [firstZero, hb]
      omega

theorem parseDataUri_ok_props {d : Block} {len : Nat} {mime : Block} {ds dl : Nat}
    (h : GlTF.B64.parseDataUri d len = .ok mime ds dl) :
    mime.length ≤ 63 ∧ ds + dl = len ∧ ds ≤ len := by
  unfold GlTF.B64.parseDataUri at h
  dsimp only at h
  by_cases hpre : 5 ≤ len ∧ (List.take len d).take 5 = GlTF.B64.dataUriPrefix
  · rw [if_pos hpre] at h
    cases hs : GlTF.B64.firstSemiFrom 0 ((List.take len d).drop 5) with
    | none => simp [hs] at h
    | some rel =>
      rw [hs] at h
      dsimp only at h
      by_cases hb64 : 7 ≤ len - (5 + rel + 1) ∧
          List.take 7 (List.drop (5 + rel + 1) (List.take len d)) = GlTF.B64.base64Marker
      · rw [if_pos hb64] at h
        injection h with hm hds hdl
        constructor
        · have hmime : mime = List.take (min rel 63) (List.drop 5 (List.take len d)) := hm.symm
          rw [hmime, List.length_take]
          exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
        · constructor
          · omega
          · omega
      · rw [if_neg hb64] at h
        cases h
  · rw [if_neg hpre] at h
    cases h

theorem ptrPack_offset_lt (b o : Nat) (hb : b < 4294967296) (ho : o < 4294967295) :
    ptrPack (.ptr b o) < 256 ^ 8 := by
  have hM : (256 : Nat) ^ 8 = 4294967296 * 4294967296 := by decide
  have hlin : 1 + b * 4294967296 + o < 4294967296 * 4294967296 := by omega
  simpa [ptrPack, hM] using hlin

theorem load_u64_of_block (m : Mem) (b : Nat) (blk : Block) (o val : Nat)
    (hm : m b = some blk) (ho : o + 8 ≤ blk.length) (hval : val < 256 ^ 8)
    (he : List.take 8 (List.drop o blk) = encodeLE 8 val) :
    load m (.int IntTy.u64) (.ptr b o) = .ok (.int IntTy.u64 val) := by
  have hbytes : IntTy.u64.bytes = 8 := rfl
  have hsize : Ty.size (.int IntTy.u64) = 8 := hbytes
  simp only [load, readBytes, hm, ho, ite_true, Res.bind_eq, Res.bind_ok, hsize]
  rw [he, decodeLE_encodeLE, Nat.mod_eq_of_lt hval]
  rfl

theorem parseResultBlock_ok_slices
    (rblk : Block) (roff ub uo ds dl : Nat) (mime : Block)
    (hr : roff + 80 ≤ rblk.length) (hmlen : mime.length ≤ 63) :
    let blk := parseResultBlock rblk roff ub uo (.ok mime ds dl)
    List.take 8 (List.drop roff blk) =
        encodeLE 8 (ptrPack (.ptr ub (uo + ds))) ∧
      List.take 8 (List.drop (roff + 8) blk) = encodeLE 8 dl ∧
      List.take (mime.length + 1) (List.drop (roff + 16) blk) = mime ++ [0] ∧
      blk.length = rblk.length ∧ Agree rblk blk roff := by
  intro blk
  let mime0 : Block := mime ++ [0]
  let encPtr : Block := encodeLE 8 (ptrPack (.ptr ub (uo + ds)))
  let encLen : Block := encodeLE 8 dl
  let b0 : Block := splice rblk (roff + 16) mime0
  let b1 : Block := splice b0 roff encPtr
  let b2 : Block := splice b1 (roff + 8) encLen
  have hblk : blk = b2 := by
    simp [blk, parseResultBlock, b0, b1, b2, encPtr, encLen, mime0]
  have hmime0len : mime0.length = mime.length + 1 := by simp [mime0]
  have hptrlen : encPtr.length = 8 := encodeLE_length 8 _
  have hlenlen : encLen.length = 8 := encodeLE_length 8 _
  have h16 : roff + 16 + mime0.length ≤ rblk.length := by omega
  have hb0len : b0.length = rblk.length := by
    simp only [b0]
    exact splice_length rblk (roff + 16) mime0 h16
  have hb1_bound : roff + encPtr.length ≤ b0.length := by omega
  have hb1len : b1.length = rblk.length := by
    simp only [b1]
    rw [splice_length b0 roff encPtr hb1_bound, hb0len]
  have hb2_bound : roff + 8 + encLen.length ≤ b1.length := by omega
  have hb2len : b2.length = rblk.length := by
    simp only [b2]
    rw [splice_length b1 (roff + 8) encLen hb2_bound, hb1len]
  have hPtr1 : List.take 8 (List.drop roff b2) =
      List.take 8 (List.drop roff b1) :=
    read_prefix b1 (roff + 8) encLen hb2_bound roff 8 (by omega)
  have hPtr2 : List.take 8 (List.drop roff b1) = encPtr := by
    have h := splice_inside b0 roff encPtr hb1_bound
    rw [hptrlen] at h
    simpa using h
  have hData : List.take 8 (List.drop (roff + 8) b2) = encLen := by
    have h := splice_inside b1 (roff + 8) encLen hb2_bound
    rw [hlenlen] at h
    simpa using h
  have hMime1 : List.take (mime.length + 1) (List.drop (roff + 16) b2) =
      List.take (mime.length + 1) (List.drop (roff + 16) b1) :=
    read_suffix b1 (roff + 8) encLen hb2_bound (roff + 16) (mime.length + 1) (by omega)
  have hMime2 : List.take (mime.length + 1) (List.drop (roff + 16) b1) =
      List.take (mime.length + 1) (List.drop (roff + 16) b0) :=
    read_suffix b0 roff encPtr hb1_bound (roff + 16) (mime.length + 1) (by omega)
  have hMime3 : List.take (mime.length + 1) (List.drop (roff + 16) b0) = mime0 := by
    have h := splice_inside rblk (roff + 16) mime0 h16
    rw [hmime0len] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hblk, hPtr1, hPtr2]
  · rw [hblk, hData]
  · rw [hblk, hMime1, hMime2, hMime3]
  · rw [hblk, hb2len]
  · rw [hblk]
    exact ((Agree.splice h16 (by omega)).trans (Agree.splice hb1_bound (Nat.le_refl _))).trans
      (Agree.splice hb2_bound (by omega))

/-! ## Body shape -/

def duFailBranch : Stmt :=
  .seq (.store (.int IntTy.u64) (.var 3) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
    (.ret (some (.const .null)))
def duAlloc : Stmt := .call (some 6) 70 [(.var 0), (.const (.int IntTy.u64 80))]
def duParseCall : Stmt := .call (some 9) 39 [(.var 1), (.var 2), (.var 6)]
def duMimeCond : Expr :=
  .land (.var 4) (.bin .gt (some IntTy.u64) (.var 5) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
def duMimeBody : Stmt :=
  .seq (.set 7 (.strlen (.field (.var 6) 16)))
    (.seq (.ite (.bin .ge (some IntTy.u64) (.var 7) (.var 5))
        (.set 7 (.bin .sub (some IntTy.u64) (.var 5)
          (.cast IntTy.u64 (.const (.int IntTy.u32 1))))) .skip)
      (.seq (.seq (.set 8 (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
          Gen.tg3__decode_data_uri_loop0)
        (.store (.int IntTy.i8) (.index (.var 4) (.var 7) 1)
          (.cast IntTy.i8 (.const (.int IntTy.i32 0))))))
def duB64Call : Stmt :=
  .call (some 10) 52
    [(.load .ptr (.field (.var 6) 0)), (.load (.int IntTy.u64) (.field (.var 6) 8)),
     (.var 3), (.var 0)]
def duB64Tail : Stmt := .seq duB64Call (.ret (some (.var 10)))
def duMimeTail : Stmt :=
  .seq (.ite duMimeCond duMimeBody .skip) duB64Tail

def duRest : Stmt :=
  (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 6)) (.seq (.store (.int ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) (.ret (some (.const .null)))) .skip) (.seq (.call (some 9) 39 [(.var 1), (.var 2), (.var 6)]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 9)) (.seq (.store (.int ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) (.ret (some (.const .null)))) .skip) (.seq (.ite (.land (.var 4) (.bin .gt (some ⟨64, false⟩) (.var 5) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))) (.seq (.set 7 (.strlen (.field (.var 6) 16))) (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 7) (.var 5)) (.set 7 (.bin .sub (some ⟨64, false⟩) (.var 5) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1))))) .skip) (.seq (.seq (.set 8 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) Gen.tg3__decode_data_uri_loop0) (.store (.int ⟨8, true⟩) (.index (.var 4) (.var 7) 1) (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 0))))))) .skip) (.seq (.call (some 10) 52 [(.load .ptr (.field (.var 6) 0)), (.load (.int ⟨64, false⟩) (.field (.var 6) 8)), (.var 3), (.var 0)]) (.ret (some (.var 10))))))))
theorem decode_data_uri_body_eq :
    Gen.tg3__decode_data_uri.body = .seq duAlloc duRest := rfl

theorem decode_data_uri_body_ok_shape :
    Gen.tg3__decode_data_uri.body =
      .seq duAlloc
        (.seq (.ite (.un .lnot IntTy.i32 (.var 6)) duFailBranch .skip)
          (.seq duParseCall
            (.seq (.ite (.un .lnot IntTy.i32 (.var 9)) duFailBranch .skip)
              duMimeTail))) := by
  rw [decode_data_uri_body_eq]
  simp only [duRest, duFailBranch, duParseCall, duMimeTail, duMimeCond,
    duMimeBody, duB64Tail, duB64Call, IntTy.i8, IntTy.i32, IntTy.u64]
  rfl

theorem truthy_not_null_var (loc : Locals) (m : Mem) (ro : Bool) (i : Nat)
    (h : loc i = some .null) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.un .lnot IntTy.i32 (.var i)) (boolVal true) := by
  have hv : EvE Gen.prog ⟨loc, m, ro⟩ (.var i) .null := EvE.var h
  exact EvE.un hv (by simp [evalUn, truthy, boolVal])

theorem exs_store_u64_zero_at (loc : Locals) (m : Mem) (i obp oop : Nat)
    (olblk : Block) (hp : loc i = some (.ptr obp oop))
    (hoblk : m obp = some olblk) (ho : oop + 8 ≤ olblk.length) :
    ExS Gen.prog ⟨loc, m, false⟩
      (.store (.int IntTy.u64) (.var i) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
      .normal ⟨loc, m.upd obp (splice olblk oop (encodeLE 8 0)), false⟩ := by
  have hv : EvE Gen.prog ⟨loc, m, false⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
    EvE.cast (EvE.const _) evalCast_u64_i32_zero
  refine ExS.store (EvE.var hp) hv rfl ?_
  exact store_int m obp oop olblk hoblk IntTy.u64 0
    (by simpa [IntTy.u64, IntTy.bytes] using ho)

theorem frameLocals3_0 (a b c : Val) :
    frameLocals [0, 1, 2] [a, b, c] 0 = some a := by
  show (match List.idxOf? 0 [0,1,2] with | some k => [a,b,c][k]? | none => none) = some a
  rfl
theorem frameLocals3_1 (a b c : Val) :
    frameLocals [0, 1, 2] [a, b, c] 1 = some b := by
  show (match List.idxOf? 1 [0,1,2] with | some k => [a,b,c][k]? | none => none) = some b
  rfl
theorem frameLocals3_2 (a b c : Val) :
    frameLocals [0, 1, 2] [a, b, c] 2 = some c := by
  show (match List.idxOf? 2 [0,1,2] with | some k => [a,b,c][k]? | none => none) = some c
  rfl

theorem truthy_not_ptr_var (loc : Locals) (m : Mem) (ro : Bool) (i b o : Nat)
    (h : loc i = some (.ptr b o)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.un .lnot IntTy.i32 (.var i)) (boolVal false) := by
  have hv : EvE Gen.prog ⟨loc, m, ro⟩ (.var i) (.ptr b o) := EvE.var h
  exact EvE.un hv (by simp [evalUn, truthy, boolVal])

theorem du_loop_eq : Gen.tg3__decode_data_uri_loop0 =
    .loop
      (.ite (.bin .lt (some IntTy.u64) (.var 8) (.var 7))
        (.store (.int IntTy.i8) (.index (.var 4) (.var 8) 1)
          (.load (.int IntTy.i8) (.index (.field (.var 6) 16) (.var 8) 1))) .brk)
      (.set 8 (.cast IntTy.u64
        (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var 8))
          (.const (.int IntTy.u64 1))))) := rfl

/-- The MIME copy loop: copies `mlen` bytes from `sblk[so+16 ..]` to
    `dblk[doff ..]`, where the source/destination blocks are distinct. -/
theorem mem_upd_of_eq (m : Mem) (b : Nat) (blk : Block) (h : m b = some blk) :
    m.upd b blk = m := by
  funext b'
  by_cases hb : b' = b
  · subst hb; simp [Mem.upd, h]
  · simp [Mem.upd, hb]

theorem duLoop_exs
    (m : Mem) (sb dm so doff mlen : Nat) (sblk dblk source : Block)
    (hsb : m sb = some sblk) (hdm : m dm = some dblk) (hdisj : sb ≠ dm)
    (hso : so + 16 + mlen ≤ sblk.length)
    (hslice : List.take mlen (List.drop (so + 16) sblk) = source)
    (hsrclen : source.length = mlen)
    (hcap : doff + mlen ≤ dblk.length)
    (hmlen64 : mlen < 18446744073709551616) :
    ∀ (loc : Locals),
      loc 4 = some (.ptr dm doff) →
      loc 6 = some (.ptr sb so) →
      loc 7 = some (.int IntTy.u64 mlen) →
      loc 8 = some (.int IntTy.u64 0) →
      ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3__decode_data_uri_loop0 .normal
        ⟨loc.upd 8 (.int IntTy.u64 mlen),
          m.upd dm (splice dblk doff source), false⟩ := by
  let loopBody : Stmt :=
    .ite (.bin .lt (some IntTy.u64) (.var 8) (.var 7))
      (.store (.int IntTy.i8) (.index (.var 4) (.var 8) 1)
        (.load (.int IntTy.i8) (.index (.field (.var 6) 16) (.var 8) 1))) .brk
  let loopStep : Stmt :=
    .set 8 (.cast IntTy.u64
      (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var 8))
        (.const (.int IntTy.u64 1))))
  have aux : ∀ (k i : Nat) (loc : Locals) (m0 : Mem) (cur : Block),
      k = mlen - i → i ≤ mlen →
      m0 dm = some cur →
      cur = splice dblk doff (source.take i) →
      m0 sb = some sblk →
      loc 4 = some (.ptr dm doff) →
      loc 6 = some (.ptr sb so) →
      loc 7 = some (.int IntTy.u64 mlen) →
      loc 8 = some (.int IntTy.u64 i) →
      ExS Gen.prog ⟨loc, m0, false⟩ Gen.tg3__decode_data_uri_loop0 .normal
        ⟨loc.upd 8 (.int IntTy.u64 mlen),
          m0.upd dm (splice cur (doff + i) (source.drop i)), false⟩ := by
    intro k
    induction k with
    | zero =>
      intro i loc m0 cur hk hi hcurmem hcurdef hsb0 h4 h6 h7 h8
      have hieq : i = mlen := by omega
      subst i
      have h8' : loc 8 = some (.int IntTy.u64 mlen) := h8
      have hcond : EvE Gen.prog ⟨loc, m0, false⟩
          (.bin .lt (some IntTy.u64) (.var 8) (.var 7)) (boolVal false) := by
        have hb := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m0, false⟩) h8')
          (EvE.var (p := Gen.prog) (s := ⟨loc, m0, false⟩) h7)
          (evalBin_lt_u64 mlen mlen hmlen64 hmlen64)
        simpa [show ¬ mlen < mlen by omega, boolVal] using hb
      have hbrk : ExS Gen.prog ⟨loc, m0, false⟩ loopBody .brk ⟨loc, m0, false⟩ :=
        ExS.ite (a := .store (.int IntTy.i8) (.index (.var 4) (.var 8) 1)
              (.load (.int IntTy.i8) (.index (.field (.var 6) 16) (.var 8) 1)))
          (b := .brk) (bc := false) hcond (truthy_boolVal false) ExS.brk
      have hloop := ExS.loop_brk (body := loopBody) (step := loopStep) hbrk
      have hl : loc.upd 8 (.int IntTy.u64 mlen) = loc :=
        Locals.upd_of_eq loc 8 _ h8'
      have hdrop0 : source.drop mlen = [] := by
        have h1 : source.length = mlen := hsrclen
        rw [← h1, List.drop_length]
      have hupd : m0.upd dm cur = m0 := mem_upd_of_eq m0 dm cur hcurmem
      rw [du_loop_eq]
      simpa [loopBody, loopStep, hl, hdrop0, splice_nil, hupd] using hloop
    | succ k ih =>
      intro i loc m0 cur hk hi hcurmem hcurdef hsb0 h4 h6 h7 h8
      have hilt : i < mlen := by omega
      let c : UInt8 := source[i]'(by omega)
      have hcSome : source[i]? = some c := by
        rw [List.getElem?_eq_getElem (by omega)]
      have hcond : EvE Gen.prog ⟨loc, m0, false⟩
          (.bin .lt (some IntTy.u64) (.var 8) (.var 7)) (boolVal true) := by
        have hb := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m0, false⟩) h8)
          (EvE.var (p := Gen.prog) (s := ⟨loc, m0, false⟩) h7)
          (evalBin_lt_u64 i mlen (by omega) hmlen64)
        simpa [hilt, boolVal] using hb
      have hcur_len_i : (source.take i).length = i := by
        rw [List.length_take]
        simp [hsrclen, Nat.min_eq_left (by omega : i ≤ mlen)]
      have hcur_len : cur.length = dblk.length := by
        rw [hcurdef]
        apply splice_length
        rw [hcur_len_i]; omega
      have hm0_dm : m0 dm = some cur := hcurmem
      have hm0_sb : m0 sb = some sblk := hsb0
      have hptr6 : EvE Gen.prog ⟨loc, m0, false⟩ (.field (.var 6) 16)
          (.ptr sb (so + 16)) := by
        refine EvE.field (EvE.var (p := Gen.prog) (s := ⟨loc, m0, false⟩) h6) ?_
        simp [ptrAddN, hm0_sb, show so + 16 ≤ sblk.length by omega]
      have hidxSrc : EvE Gen.prog ⟨loc, m0, false⟩
          (.index (.field (.var 6) 16) (.var 8) 1) (.ptr sb (so + 16 + i)) := by
        refine EvE.index hptr6 (EvE.var (p := Gen.prog) (s := ⟨loc, m0, false⟩) h8) ?_
        simp [IntTy.u64, ptrAddN, hm0_sb, show so + 16 + i ≤ sblk.length by omega]
      have hbyte : sblk[so + 16 + i]? = some c := by
        have h := getElem?_take_drop_slice hslice (o := so + 16) (xs := source) hilt
        simpa [hcSome] using h
      have hload : EvE Gen.prog ⟨loc, m0, false⟩
          (.load (.int IntTy.i8) (.index (.field (.var 6) 16) (.var 8) 1))
          (.int IntTy.i8 c.toNat) := by
        refine EvE.load hidxSrc ?_
        exact load_i8_byte m0 sb sblk (so + 16 + i) c hm0_sb
          (by omega) hbyte
      have hidxDst : EvE Gen.prog ⟨loc, m0, false⟩
          (.index (.var 4) (.var 8) 1) (.ptr dm (doff + i)) := by
        refine EvE.index (EvE.var (p := Gen.prog) (s := ⟨loc, m0, false⟩) h4)
          (EvE.var (p := Gen.prog) (s := ⟨loc, m0, false⟩) h8) ?_
        simp [IntTy.u64, ptrAddN, hm0_dm, show doff + i ≤ cur.length by omega]
      let cur2 : Block := splice cur (doff + i) [c.toNat.toUInt8]
      have hstore : ExS Gen.prog ⟨loc, m0, false⟩
          (.store (.int IntTy.i8) (.index (.var 4) (.var 8) 1)
            (.load (.int IntTy.i8) (.index (.field (.var 6) 16) (.var 8) 1)))
          .normal
          ⟨loc, m0.upd dm cur2, false⟩ := by
        refine ExS.store hidxDst hload rfl ?_
        have h := store_i8_byte m0 dm (doff + i) cur hm0_dm
          c.toNat (by omega) (UInt8.toNat_lt c)
        simpa [cur2] using h
      have hcondTrue : truthy (boolVal true) = .ok true := truthy_boolVal true
      have hbody : ExS Gen.prog ⟨loc, m0, false⟩ loopBody .normal
          ⟨loc, m0.upd dm cur2, false⟩ :=
        ExS.ite (a := .store (.int IntTy.i8) (.index (.var 4) (.var 8) 1)
              (.load (.int IntTy.i8) (.index (.field (.var 6) 16) (.var 8) 1)))
          (b := .brk) (bc := true) hcond hcondTrue hstore
      have hinc : ExS Gen.prog ⟨loc, m0.upd dm cur2, false⟩ loopStep .normal
          ⟨loc.upd 8 (.int IntTy.u64 (i + 1)), m0.upd dm cur2, false⟩ :=
        ExS.set (evIncU64Var loc (m0.upd dm cur2) false 8 i (by omega) h8)
      have hbyteEq : c.toNat.toUInt8 = c := by
        simp [Nat.toUInt8]
      have htake : source.take i ++ [c] = source.take (i + 1) := by
        rw [List.take_add_one]
        rw [List.getElem?_eq_getElem (by omega)]
        rfl
      have hsp : splice (splice dblk doff (source.take i)) (doff + (source.take i).length) [c] =
          splice dblk doff (source.take (i + 1)) := by
        have hbd : doff + (source.take i).length + [c].length ≤ dblk.length := by
          rw [hcur_len_i]; simp; omega
        rw [splice_append dblk doff (source.take i) [c] hbd, htake]
      have hcur'def : splice cur (doff + i) [c] =
          splice dblk doff (source.take (i + 1)) := by
        rw [hcurdef]
        rw [show doff + i = doff + (source.take i).length by rw [hcur_len_i]]
        exact hsp
      let cur' : Block := splice cur (doff + i) [c]
      have hnext_mem : m0.upd dm cur2 = m0.upd dm cur' := by
        simp [cur2, cur', hbyteEq]
      have hinc' : ExS Gen.prog ⟨loc, m0.upd dm cur', false⟩ loopStep .normal
          ⟨loc.upd 8 (.int IntTy.u64 (i + 1)), m0.upd dm cur', false⟩ := by
        rw [← hnext_mem]
        exact hinc
      have hbody' : ExS Gen.prog ⟨loc, m0, false⟩ loopBody .normal
          ⟨loc, m0.upd dm cur', false⟩ := by
        rw [← hnext_mem]
        exact hbody
      have hrec := ih (i + 1) (loc.upd 8 (.int IntTy.u64 (i + 1)))
        (m0.upd dm cur') cur' (by omega) (by omega)
        (by simp [Mem.upd]) hcur'def
        (by simp [Mem.upd, hdisj, hsb0])
        (by simp [Locals.upd, h4]) (by simp [Locals.upd, h6])
        (by simp [Locals.upd, h7]) (by simp [Locals.upd])
      have hX : splice cur' (doff + (i + 1)) (source.drop (i + 1)) =
          splice cur (doff + i) (source.drop i) := by
        have hdrop : source.drop i = c :: source.drop (i + 1) := by
          have hlt : i < source.length := by omega
          rw [List.drop_eq_getElem_cons hlt]
        let rest := source.drop (i + 1)
        have hrestlen : rest.length = mlen - (i + 1) := by
          simp [rest, List.length_drop, hsrclen]
        have hbd2 : (doff + i) + [c].length + rest.length ≤ cur.length := by
          rw [hrestlen, hcur_len]
          simp
          omega
        have hs := splice_append cur (doff + i) [c] rest hbd2
        rw [hdrop]
        change splice (splice cur (doff + i) [c]) (doff + (i + 1)) rest =
          splice cur (doff + i) (c :: rest)
        exact hs
      have hfinal : (m0.upd dm cur').upd dm
          (splice cur' (doff + (i + 1)) (source.drop (i + 1))) =
          m0.upd dm (splice cur (doff + i) (source.drop i)) := by
        rw [Mem.upd_upd, hX]
      rw [du_loop_eq]
      refine ExS.loop_next (body := loopBody) (step := loopStep)
        hbody' (Or.inl rfl) hinc' ?_
      rw [← du_loop_eq]
      rw [hfinal] at hrec
      simpa [Locals.upd_upd] using hrec
  intro loc h4 h6 h7 h8
  have hcur0 : dblk = splice dblk doff (source.take 0) := by
    rw [List.take_zero, splice_nil]
  have hrec := aux mlen 0 loc m dblk rfl (by omega) hdm hcur0 hsb
    h4 h6 h7 h8
  simpa using hrec


/-- MIME copy block: compute the NUL-terminated length in the parsed result
    block, clamp it to `out_mime_cap - 1`, copy into `out_mime`, and append
    a terminating NUL. -/
theorem decode_data_uri_mime_copy
    (loc : Locals) (m : Mem) (rb ro mb mo cap : Nat) (pb mblk : Block)
    (mime : Block)
    (h4 : loc 4 = some (.ptr mb mo))
    (h5 : loc 5 = some (.int IntTy.u64 cap))
    (h6 : loc 6 = some (.ptr rb ro))
    (hm_r : m rb = some pb) (hm_m : m mb = some mblk)
    (hdisj : rb ≠ mb)
    (hpblen : ro + 80 ≤ pb.length)
    (hmime_slice : List.take (mime.length + 1) (List.drop (ro + 16) pb) = mime ++ [0])
    (hmlen : mime.length ≤ 63)
    (hcap_pos : 0 < cap)
    (hcap64 : cap < 18446744073709551616)
    (hcap_room : mo + cap ≤ mblk.length) :
    let copyLen := if firstZero mime ≥ cap then cap - 1 else firstZero mime
    ExS Gen.prog ⟨loc, m, false⟩ duMimeBody .normal
      ⟨(loc.upd 7 (.int IntTy.u64 copyLen)).upd 8 (.int IntTy.u64 copyLen),
        m.upd mb (splice mblk mo (mime.take copyLen ++ [0])), false⟩ := by
  intro copyLen
  have hfz_le : firstZero mime ≤ mime.length := firstZero_le_length mime
  have hfz_lt64 : firstZero mime < 18446744073709551616 := by omega
  have hcopy_le_mime : copyLen ≤ mime.length := by
    dsimp only [copyLen]
    split
    · rename_i hge
      omega
    · omega
  have hcopy_lt_cap : copyLen < cap := by
    dsimp only [copyLen]
    split
    · omega
    · rename_i hlt
      omega
  have hcopy_le_cap : copyLen ≤ cap := by omega
  have hcopy_lt64 : copyLen < 18446744073709551616 := by omega
  -- field pointer and strlen
  have hfield : EvE Gen.prog ⟨loc, m, false⟩ (.field (.var 6) 16) (.ptr rb (ro + 16)) := by
    refine EvE.field (EvE.var (p := Gen.prog) (s := ⟨loc, m, false⟩) h6) ?_
    simp [ptrAddN, hm_r, show ro + 16 ≤ pb.length by omega]
  have hp := firstZero_props mime
  have hfz_lt_slice : firstZero mime < mime.length + 1 := by omega
  have hnul : pb[ro + 16 + firstZero mime]? = some 0 := by
    have h := getElem?_take_drop_slice hmime_slice (o := ro + 16) (xs := mime ++ [0]) hfz_lt_slice
    rw [hp.1] at h
    exact h
  have hnonul : ∀ i < firstZero mime, pb[ro + 16 + i]? ≠ some 0 := by
    intro i hi
    have h := getElem?_take_drop_slice hmime_slice (o := ro + 16) (xs := mime ++ [0])
      (by omega : i < mime.length + 1)
    rw [h]
    exact hp.2 i hi
  have hstrlenFrom : strlenFrom pb (ro + 16) = some (ro + 16 + firstZero mime) :=
    strlenFrom_eq_of pb (firstZero mime) (ro + 16) hnul hnonul
  have hstrlenAt : strlenAt m (.ptr rb (ro + 16)) = .ok (.int IntTy.u64 (firstZero mime)) := by
    have hsub : ro + 16 + firstZero mime - (ro + 16) = firstZero mime := by omega
    simp [strlenAt, hm_r, hstrlenFrom, hsub]
  have hstrlenE : EvE Gen.prog ⟨loc, m, false⟩ (.strlen (.field (.var 6) 16))
      (.int IntTy.u64 (firstZero mime)) :=
    EvE.strlen hfield hstrlenAt
  let l7 := loc.upd 7 (.int IntTy.u64 (firstZero mime))
  have hset7 : ExS Gen.prog ⟨loc, m, false⟩
      (.set 7 (.strlen (.field (.var 6) 16))) .normal ⟨l7, m, false⟩ :=
    ExS.set hstrlenE
  -- clamping branch
  have h7l : l7 7 = some (.int IntTy.u64 (firstZero mime)) := by simp [l7, Locals.upd]
  have h5l : l7 5 = some (.int IntTy.u64 cap) := by simp [l7, Locals.upd, h5]
  have hcond : EvE Gen.prog ⟨l7, m, false⟩
      (.bin .ge (some IntTy.u64) (.var 7) (.var 5))
      (boolVal (firstZero mime ≥ cap)) := by
    exact EvE.bin (EvE.var (p := Gen.prog) (s := ⟨l7, m, false⟩) (i := 7) h7l)
      (EvE.var (p := Gen.prog) (s := ⟨l7, m, false⟩) (i := 5) h5l)
      (evalBin_ge_u64 (firstZero mime) cap hfz_lt64 hcap64)
  have hc1 : EvE Gen.prog ⟨l7, m, false⟩
      (.cast IntTy.u64 (.const (.int IntTy.u32 1))) (.int IntTy.u64 1) :=
    EvE.cast (EvE.const _) (evalCast_u64_u32_lt 1 (by decide))
  have hsub : EvE Gen.prog ⟨l7, m, false⟩
      (.bin .sub (some IntTy.u64) (.var 5) (.cast IntTy.u64 (.const (.int IntTy.u32 1))))
      (.int IntTy.u64 (cap - 1)) := by
    have hb := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨l7, m, false⟩) (i := 5) h5l) hc1
      (evalBin_sub_u64 cap 1 hcap64 (by decide))
    have hle : 1 ≤ cap := by omega
    simpa [hle] using hb
  have hite : ExS Gen.prog ⟨l7, m, false⟩
      (.ite (.bin .ge (some IntTy.u64) (.var 7) (.var 5))
        (.set 7 (.bin .sub (some IntTy.u64) (.var 5)
          (.cast IntTy.u64 (.const (.int IntTy.u32 1))))) .skip)
      .normal ⟨l7.upd 7 (.int IntTy.u64 copyLen), m, false⟩ := by
    dsimp only [copyLen]
    split
    · rename_i hge
      have hbc : decide (firstZero mime ≥ cap) = true := decide_eq_true_eq.mpr hge
      have ht : truthy (boolVal (firstZero mime ≥ cap)) = .ok true := by
        rw [truthy_boolVal]; exact congrArg Res.ok hbc
      exact ExS.ite (a := .set 7 (.bin .sub (some IntTy.u64) (.var 5)
          (.cast IntTy.u64 (.const (.int IntTy.u32 1))))) (b := .skip) (bc := true)
        hcond ht (ExS.set hsub)
    · rename_i hnge
      have hbc : decide (firstZero mime ≥ cap) = false := decide_eq_false_iff_not.mpr hnge
      have hf : truthy (boolVal (firstZero mime ≥ cap)) = .ok false := by
        rw [truthy_boolVal]; exact congrArg Res.ok hbc
      have hloc : l7.upd 7 (.int IntTy.u64 (firstZero mime)) = l7 :=
        Locals.upd_of_eq l7 7 _ h7l
      have hsk := ExS.ite (a := .set 7 (.bin .sub (some IntTy.u64) (.var 5)
          (.cast IntTy.u64 (.const (.int IntTy.u32 1))))) (b := .skip) (bc := false)
        hcond hf ExS.skip
      simpa [hloc] using hsk
  let lM := l7.upd 7 (.int IntTy.u64 copyLen)
  have h6M : lM 6 = some (.ptr rb ro) := by simp [lM, l7, Locals.upd, h6]
  have h4M : lM 4 = some (.ptr mb mo) := by simp [lM, l7, Locals.upd, h4]
  have h7M : lM 7 = some (.int IntTy.u64 copyLen) := by simp [lM, Locals.upd]
  -- set loop index 8 = 0
  have hzeroCast : EvE Gen.prog ⟨lM, m, false⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
    EvE.cast (EvE.const _) evalCast_u64_i32_zero
  have hset8 : ExS Gen.prog ⟨lM, m, false⟩
      (.set 8 (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .normal
      ⟨lM.upd 8 (.int IntTy.u64 0), m, false⟩ :=
    ExS.set hzeroCast
  -- source slice for the loop
  have hsrcSlice : List.take copyLen (List.drop (ro + 16) pb) = mime.take copyLen := by
    calc List.take copyLen (List.drop (ro + 16) pb)
        = List.take copyLen (List.take (mime.length + 1) (List.drop (ro + 16) pb)) := by
          rw [List.take_take, Nat.min_eq_left (by omega : copyLen ≤ mime.length + 1)]
      _ = List.take copyLen (mime ++ [0]) := by rw [hmime_slice]
      _ = mime.take copyLen := by
          rw [List.take_append]
          have hsub0 : copyLen - mime.length = 0 := Nat.sub_eq_zero_of_le hcopy_le_mime
          simp [hsub0]
  have hsrclen : (mime.take copyLen).length = copyLen := by
    rw [List.length_take]
    exact Nat.min_eq_left hcopy_le_mime
  have hso : ro + 16 + copyLen ≤ pb.length := by omega
  have hcap_loop : mo + copyLen ≤ mblk.length := by omega
  let lLoop : Locals := lM.upd 8 (.int IntTy.u64 0)
  have hloop0 := duLoop_exs m rb mb ro mo copyLen pb mblk (mime.take copyLen)
    hm_r hm_m hdisj hso hsrcSlice hsrclen hcap_loop hcopy_lt64
  have hloop : ExS Gen.prog ⟨lLoop, m, false⟩ Gen.tg3__decode_data_uri_loop0 .normal
      ⟨lLoop.upd 8 (.int IntTy.u64 copyLen),
        m.upd mb (splice mblk mo (mime.take copyLen)), false⟩ :=
    hloop0 lLoop
      (by simp [lLoop, lM, l7, Locals.upd, h4])
      (by simp [lLoop, lM, l7, Locals.upd, h6])
      (by simp [lLoop, lM, Locals.upd])
      (by simp [lLoop, Locals.upd])
  let lDone : Locals := lLoop.upd 8 (.int IntTy.u64 copyLen)
  let mDone : Mem := m.upd mb (splice mblk mo (mime.take copyLen))
  let cur : Block := splice mblk mo (mime.take copyLen)
  have hmDone_mb : mDone mb = some cur := by simp [mDone, cur, Mem.upd]
  have hcur_len : cur.length = mblk.length := by
    apply splice_length
    omega
  have h4Done : lDone 4 = some (.ptr mb mo) := by
    simp [lDone, lLoop, lM, l7, Locals.upd, h4]
  have h7Done : lDone 7 = some (.int IntTy.u64 copyLen) := by
    simp [lDone, lLoop, lM, Locals.upd]
  have hidx : EvE Gen.prog ⟨lDone, mDone, false⟩
      (.index (.var 4) (.var 7) 1) (.ptr mb (mo + copyLen)) := by
    refine EvE.index (EvE.var (p := Gen.prog) (s := ⟨lDone, mDone, false⟩) h4Done)
      (EvE.var (p := Gen.prog) (s := ⟨lDone, mDone, false⟩) h7Done) ?_
    simp [IntTy.u64, ptrAddN, hmDone_mb, hcur_len, Nat.mul_one, hcap_loop]
  have hval0 : EvE Gen.prog ⟨lDone, mDone, false⟩
      (.cast IntTy.i8 (.const (.int IntTy.i32 0))) (.int IntTy.i8 0) :=
    EvE.cast (EvE.const _) evalCast_i8_i32_zero
  have hstoreEq : C.store mDone (.int IntTy.i8) (.ptr mb (mo + copyLen))
      (.int IntTy.i8 0) =
      .ok (mDone.upd mb (splice cur (mo + copyLen) [(0 : Nat).toUInt8])) :=
    store_i8_byte mDone mb (mo + copyLen) cur hmDone_mb 0
      (by rw [hcur_len]; omega) (by decide)
  have hstoreNul : ExS Gen.prog ⟨lDone, mDone, false⟩
      (.store (.int IntTy.i8) (.index (.var 4) (.var 7) 1)
        (.cast IntTy.i8 (.const (.int IntTy.i32 0)))) .normal
      ⟨lDone,
        mDone.upd mb (splice cur (mo + copyLen) [(0 : Nat).toUInt8]), false⟩ :=
    ExS.store hidx hval0 rfl hstoreEq
  -- combine the copied prefix and the terminating NUL
  have hcomb : mDone.upd mb (splice cur (mo + copyLen) [(0 : Nat).toUInt8]) =
      m.upd mb (splice mblk mo (mime.take copyLen ++ [0])) := by
    have h0u : ((0 : Nat).toUInt8) = (0 : UInt8) := by simp
    rw [h0u]
    have hmd : mDone = m.upd mb (splice mblk mo (mime.take copyLen)) := rfl
    rw [hmd, Mem.upd_upd]
    have hsa := splice_append mblk mo (mime.take copyLen) [(0 : UInt8)]
      (by rw [hsrclen]; simp; omega)
    have hsa' : splice (splice mblk mo (mime.take copyLen)) (mo + copyLen)
        [(0 : UInt8)] = splice mblk mo (mime.take copyLen ++ [(0 : UInt8)]) := by
      simpa [Nat.min_eq_left hcopy_le_mime] using hsa
    simpa [cur] using congrArg (fun b => m.upd mb b) hsa' 
  rw [hcomb] at hstoreNul
  -- assemble the body
  have hseqLoop : ExS Gen.prog ⟨lM, m, false⟩
      (.seq (.set 8 (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
        Gen.tg3__decode_data_uri_loop0) .normal
      ⟨lDone, mDone, false⟩ := by
    simpa [lLoop, lDone, mDone] using ExS.seq hset8 hloop
  have hseqStore : ExS Gen.prog ⟨lM, m, false⟩
      (.seq (.seq (.set 8 (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
          Gen.tg3__decode_data_uri_loop0)
        (.store (.int IntTy.i8) (.index (.var 4) (.var 7) 1)
          (.cast IntTy.i8 (.const (.int IntTy.i32 0)))))
      .normal ⟨lDone, m.upd mb (splice mblk mo (mime.take copyLen ++ [0])), false⟩ :=
    ExS.seq hseqLoop hstoreNul
  have htail : ExS Gen.prog ⟨l7, m, false⟩
      (.seq (.ite (.bin .ge (some IntTy.u64) (.var 7) (.var 5))
          (.set 7 (.bin .sub (some IntTy.u64) (.var 5)
            (.cast IntTy.u64 (.const (.int IntTy.u32 1))))) .skip)
        (.seq (.seq (.set 8 (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
            Gen.tg3__decode_data_uri_loop0)
          (.store (.int IntTy.i8) (.index (.var 4) (.var 7) 1)
            (.cast IntTy.i8 (.const (.int IntTy.i32 0))))))
      .normal ⟨lDone, m.upd mb (splice mblk mo (mime.take copyLen ++ [0])), false⟩ :=
    ExS.seq hite hseqStore
  have hfull : ExS Gen.prog ⟨loc, m, false⟩ duMimeBody .normal
      ⟨lDone, m.upd mb (splice mblk mo (mime.take copyLen ++ [0])), false⟩ := by
    unfold duMimeBody
    exact ExS.seq hset7 htail
  have hlDone : lDone = (loc.upd 7 (.int IntTy.u64 copyLen)).upd 8 (.int IntTy.u64 copyLen) := by
    simp [lDone, lLoop, lM, l7, Locals.upd_upd]
  simpa [hlDone] using hfull


theorem evB64CallArgs
    (loc : Locals) (m : Mem) (rb ro ub uo ds dl obp oop ap : Nat)
    (pb : Block)
    (h0 : loc 0 = some (.ptr ap 0))
    (h3 : loc 3 = some (.ptr obp oop))
    (h6 : loc 6 = some (.ptr rb ro))
    (hm_r : m rb = some pb)
    (hpb16 : ro + 16 ≤ pb.length)
    (hptrSlice : List.take 8 (List.drop ro pb) =
      encodeLE 8 (ptrPack (.ptr ub (uo + ds))))
    (hlenSlice : List.take 8 (List.drop (ro + 8) pb) = encodeLE 8 dl)
    (hub32 : ub < 4294967296)
    (huods : uo + ds < 4294967295)
    (hdl64 : dl < 18446744073709551616) :
    EvArgs Gen.prog ⟨loc, m, false⟩
      [.load .ptr (.field (.var 6) 0),
       .load (.int IntTy.u64) (.field (.var 6) 8), .var 3, .var 0]
      [.ptr ub (uo + ds), .int IntTy.u64 dl, .ptr obp oop, .ptr ap 0] := by
  have hfield0 : EvE Gen.prog ⟨loc, m, false⟩ (.field (.var 6) 0) (.ptr rb ro) := by
    refine EvE.field (EvE.var (p := Gen.prog) (s := ⟨loc, m, false⟩) (i := 6) h6) ?_
    simp [ptrAddN, hm_r]; omega
  have hptrLoad : EvE Gen.prog ⟨loc, m, false⟩
      (.load .ptr (.field (.var 6) 0)) (.ptr ub (uo + ds)) := by
    refine EvE.load hfield0 ?_
    have hval := ptrPack_offset_lt ub (uo + ds) hub32 huods
    have h := load_ptr_of_block m rb pb ro (ptrPack (.ptr ub (uo + ds)))
      hm_r (by omega) hval (by simpa using hptrSlice)
    rw [ptrUnpack_pack ub (uo + ds) hub32 (by omega)] at h
    exact h
  have hfield8 : EvE Gen.prog ⟨loc, m, false⟩ (.field (.var 6) 8) (.ptr rb (ro + 8)) := by
    refine EvE.field (EvE.var (p := Gen.prog) (s := ⟨loc, m, false⟩) (i := 6) h6) ?_
    simp [ptrAddN, hm_r, show ro + 8 ≤ pb.length by omega]
  have hlenLoad : EvE Gen.prog ⟨loc, m, false⟩
      (.load (.int IntTy.u64) (.field (.var 6) 8)) (.int IntTy.u64 dl) := by
    refine EvE.load hfield8 ?_
    have hval : dl < 256 ^ 8 := by
      have hpow : (256 : Nat) ^ 8 = 18446744073709551616 := by decide
      simpa [hpow] using hdl64
    exact load_u64_of_block m rb pb (ro + 8) dl hm_r (by omega) hval (by simpa using hlenSlice)
  refine EvArgs.cons hptrLoad ?_
  refine EvArgs.cons hlenLoad ?_
  refine EvArgs.cons (EvE.var (p := Gen.prog) (s := ⟨loc, m, false⟩) (i := 3) h3) ?_
  refine EvArgs.cons (EvE.var (p := Gen.prog) (s := ⟨loc, m, false⟩) (i := 0) h0) EvArgs.nil

theorem b64_callee_h1 (loc : Locals) (m : Mem) (ub uo ds obp oop ap dl : Nat)
    (input : Block) (hinlen : input.length = dl) :
    frameLocals Gen.tg3__b64_decode.params
      [.ptr ub (uo + ds), .int IntTy.u64 dl, .ptr obp oop, .ptr ap 0] 1 =
      some (.int IntTy.u64 input.length) := by
  have hp : Gen.tg3__b64_decode.params = [0, 1, 2, 3] := rfl
  simpa [hp, hinlen] using
    frameLocals4_1 (.ptr ub (uo + ds)) (.int IntTy.u64 dl) (.ptr obp oop) (.ptr ap 0)

theorem decode_data_uri_b64_empty
    (loc : Locals) (m : Mem) (ap ub uo ds dl obp oop rb ro : Nat)
    (blk pb olblk : Block)
    (h0 : loc 0 = some (.ptr ap 0))
    (h3 : loc 3 = some (.ptr obp oop))
    (h6 : loc 6 = some (.ptr rb ro))
    (hm_u : m ub = some blk) (hm_r : m rb = some pb)
    (hm_o : m obp = some olblk)
    (hpb80 : ro + 80 ≤ pb.length)
    (hptrSlice : List.take 8 (List.drop ro pb) =
      encodeLE 8 (ptrPack (.ptr ub (uo + ds))))
    (hlenSlice : List.take 8 (List.drop (ro + 8) pb) = encodeLE 8 dl)
    (hub32 : ub < 4294967296)
    (huods : uo + ds < 4294967295)
    (hdl64 : dl < 18446744073709551616)
    (hbound_ds : (uo + ds) + dl ≤ blk.length)
    (ho : oop + 8 ≤ olblk.length)
    (hempty : List.take dl (List.drop (uo + ds) blk) = []) :
    ExS Gen.prog ⟨loc, m, false⟩ duB64Tail (.ret (some .null))
      ⟨loc.upd 10 .null,
        m.upd obp (splice olblk oop (encodeLE 8 0)), false⟩ := by
  let input : Block := List.take dl (List.drop (uo + ds) blk)
  have hinlen : input.length = dl := by
    dsimp only [input]
    rw [List.length_take, List.length_drop]
    omega
  have htake : List.take input.length (List.drop (uo + ds) blk) = input := by
    rw [hinlen]
  have hboundin : (uo + ds) + input.length ≤ blk.length := by omega
  have hemptyLen : input.length = 0 := by
    dsimp only [input]
    rw [hempty]
    rfl
  have hargs := evB64CallArgs loc m rb ro ub uo ds dl obp oop ap pb
    h0 h3 h6 hm_r (by omega) hptrSlice hlenSlice hub32 huods hdl64
  have hp : Gen.tg3__b64_decode.params = [0, 1, 2, 3] := rfl
  obtain ⟨sE, hE, hsE⟩ := b64_decode_empty_correct
    (loc := frameLocals Gen.tg3__b64_decode.params
      [.ptr ub (uo + ds), .int IntTy.u64 dl, .ptr obp oop, .ptr ap 0])
    (m := m) (ub := ub) (uo := uo + ds) (obp := obp) (oop := oop)
    (blk := blk) (olblk := olblk) (input := input)
    (h0 := by simpa [hp] using frameLocals4_0 _ _ _ _)
    (h1 := b64_callee_h1 loc m ub uo ds obp oop ap dl input hinlen)
    (h2 := by simpa [hp] using frameLocals4_2 _ _ _ _)
    hm_u htake hboundin hm_o ho hemptyLen
  have hcall := ExS.call_dst (d := 10) (f := 52) (fn := Gen.tg3__b64_decode)
    (args := [.load .ptr (.field (.var 6) 0),
      .load (.int IntTy.u64) (.field (.var 6) 8), .var 3, .var 0])
    (vs := [.ptr ub (uo + ds), .int IntTy.u64 dl, .ptr obp oop, .ptr ap 0])
    (v := .null) hargs rfl rfl hE
  have hmem : sE.mem = m.upd obp (splice olblk oop (encodeLE 8 0)) := by
    rw [hsE]
  have hcallS : ExS Gen.prog ⟨loc, m, false⟩ duB64Call .normal
      ⟨loc.upd 10 .null, m.upd obp (splice olblk oop (encodeLE 8 0)), false⟩ := by
    have hc := hcall
    rw [hmem] at hc
    simpa [duB64Call] using hc
  have hret : ExS Gen.prog
      ⟨loc.upd 10 .null, m.upd obp (splice olblk oop (encodeLE 8 0)), false⟩
      (.ret (some (.var 10))) (.ret (some .null))
      ⟨loc.upd 10 .null, m.upd obp (splice olblk oop (encodeLE 8 0)), false⟩ :=
    ExS.ret (EvE.var (p := Gen.prog)
      (s := ⟨loc.upd 10 .null, m.upd obp (splice olblk oop (encodeLE 8 0)), false⟩)
      (i := 10) (by simp [Locals.upd]))
  simpa [duB64Tail] using ExS.seq hcallS hret


theorem evMimeCond_false_null (loc : Locals) (m : Mem) (ro : Bool)
    (h4 : loc 4 = some .null) :
    EvE Gen.prog ⟨loc, m, ro⟩ duMimeCond (boolVal false) := by
  refine EvE.land_false (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 4) h4) ?_
  simp [truthy]

theorem evMimeCond_false_cap0 (loc : Locals) (m : Mem) (ro : Bool)
    (mb mo : Nat) (h4 : loc 4 = some (.ptr mb mo))
    (h5 : loc 5 = some (.int IntTy.u64 0)) :
    EvE Gen.prog ⟨loc, m, ro⟩ duMimeCond (boolVal false) := by
  have hvar4 := EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 4) h4
  have ht4 : truthy (.ptr mb mo) = .ok true := by simp [truthy]
  have hcast0 : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
    EvE.cast (EvE.const _) evalCast_u64_i32_zero
  have hgt := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 5) h5)
    hcast0 (evalBin_gt_u64 0 0 (by decide) (by decide))
  have hgtF : truthy (boolVal (decide (0 > 0))) = .ok false := by
    rw [truthy_boolVal]; rfl
  exact EvE.land_true hvar4 ht4 hgt hgtF

theorem evMimeCond_true (loc : Locals) (m : Mem) (ro : Bool)
    (mb mo cap : Nat) (h4 : loc 4 = some (.ptr mb mo))
    (h5 : loc 5 = some (.int IntTy.u64 cap))
    (hcap_pos : 0 < cap) (hcap64 : cap < 18446744073709551616) :
    EvE Gen.prog ⟨loc, m, ro⟩ duMimeCond (boolVal true) := by
  have hvar4 := EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 4) h4
  have ht4 : truthy (.ptr mb mo) = .ok true := by simp [truthy]
  have hcast0 : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
    EvE.cast (EvE.const _) evalCast_u64_i32_zero
  have hgt := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 5) h5)
    hcast0 (evalBin_gt_u64 cap 0 hcap64 (by decide))
  have hgtT : truthy (boolVal (decide (cap > 0))) = .ok true := by
    rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_true_eq.mpr hcap_pos)
  exact EvE.land_true hvar4 ht4 hgt hgtT

/-! ## Over the arena -/

theorem parseResultBlock_agree (rblk : Block) (roff ub uo : Nat) (o : GlTF.B64.DataUriOutcome)
    (hr : roff + 80 ≤ rblk.length) (hmime : ∀ mime, (o = .failBase64 mime ∨ ∃ ds dl, o = .ok mime ds dl) →
      mime.length ≤ 63) :
    Agree rblk (parseResultBlock rblk roff ub uo o) roff := by
  cases o with
  | failStart => exact Agree.refl _ _
  | failNoSemi => exact Agree.refl _ _
  | failBase64 mime =>
    have := hmime mime (Or.inl rfl)
    exact Agree.splice (by simp; omega) (by omega)
  | ok mime ds dl =>
    have := hmime mime (Or.inr ⟨ds, dl, rfl⟩)
    exact (parseResultBlock_ok_slices rblk roff ub uo ds dl mime hr this).2.2.2.2

theorem parseDataUri_mime_len {d : Block} {len : Nat} {mime : Block}
    (h : GlTF.B64.parseDataUri d len = .failBase64 mime ∨
      ∃ ds dl, GlTF.B64.parseDataUri d len = .ok mime ds dl) : mime.length ≤ 63 := by
  rcases h with h | ⟨ds, dl, h⟩
  · unfold GlTF.B64.parseDataUri at h
    dsimp only at h
    split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · injection h with hm; rw [← hm, List.length_take]; omega
    · cases h
  · exact (parseDataUri_ok_props h).1

theorem ids_alloc_sub (A : Arena) (n : Nat) : ∀ x ∈ ids A, x ∈ ids (A.alloc n).2 := by
  intro x hx
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx
  obtain ⟨C, hC, hid, -⟩ := alloc_sub A n B hB
  exact hid ▸ List.mem_map_of_mem hC

theorem firstZero_eq_spec (bs : Block) : firstZero bs = DataUri.firstZero bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih => simp [firstZero, DataUri.firstZero, ih]

theorem payload_eq (blk : Block) (uo len ds dl : Nat) (h : ds + dl = len) :
    DataUri.payload (List.take len (List.drop uo blk)) ds dl =
      List.take dl (List.drop (uo + ds) blk) := by
  unfold DataUri.payload
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]

/-- The `tg3__b64_decode` tail of `tg3__decode_data_uri`. -/
theorem du_tail (l3 : Locals) (m3 : Mem) (ap ub uo ds dl obp oop rb ro : Nat) (A1 : Arena)
    (blk pb olblk : Block) (input : Block)
    (hin : input = List.take dl (List.drop (uo + ds) blk))
    (h0 : l3 0 = some (.ptr ap 0)) (h3 : l3 3 = some (.ptr obp oop))
    (h6 : l3 6 = some (.ptr rb ro))
    (hA : ArenaAt m3 ap A1)
    (hm_u : m3 ub = some blk) (hm_r : m3 rb = some pb) (hm_o : m3 obp = some olblk)
    (hpb80 : ro + 80 ≤ pb.length)
    (hptrSlice : List.take 8 (List.drop ro pb) = encodeLE 8 (ptrPack (.ptr ub (uo + ds))))
    (hlenSlice : List.take 8 (List.drop (ro + 8) pb) = encodeLE 8 dl)
    (hub32 : ub < 4294967296) (huods : uo + ds < 4294967295) (hdl32 : dl < 4294967296)
    (hbound_ds : (uo + ds) + dl ≤ blk.length) (ho : oop + 8 ≤ olblk.length)
    (hub_f : ub ≠ ap ∧ ub ≠ allocMetaBlockId ∧ ub ∉ ids A1)
    (hob_f : obp ≠ ap ∧ obp ≠ allocMetaBlockId ∧ obp ∉ ids A1) :
    let R : Option (Nat × Nat) × List UInt8 × Arena :=
      if input.length = 0 then (none, [], A1)
      else
        let n := GlTF.B64.decodedLen (GlTF.B64.trimLenFrom input input.length) + 1
        match (A1.alloc n).1 with
        | none => (none, [], (A1.alloc n).2)
        | some p => (some p, GlTF.B64.decode (GlTF.B64.trimPad input), (A1.alloc n).2)
    ∃ lc' m', ExS Gen.prog ⟨l3, m3, false⟩ duB64Tail (.ret (some (resVal R.1))) ⟨lc', m', false⟩ ∧
      ArenaAt m' ap R.2.2 ∧ ArenaKeep m3 m' A1 ∧
      (∀ x, x ≠ ap → x ≠ allocMetaBlockId → x ∉ ids R.2.2 → x ≠ obp → m' x = m3 x) ∧
      m' obp = some (splice olblk oop (encodeLE 8 R.2.1.length)) ∧
      (∀ b o, R.1 = some (b, o) → ∃ ob, m' b = some ob ∧ o + R.2.1.length ≤ ob.length ∧
        (ob.drop o).take R.2.1.length = R.2.1) := by
  intro R
  have hinlen : input.length = dl := by rw [hin, List.length_take, List.length_drop]; omega
  have hargs := evB64CallArgs l3 m3 rb ro ub uo ds dl obp oop ap pb
    h0 h3 h6 hm_r (by omega) hptrSlice hlenSlice hub32 huods (by omega)
  have hp : Gen.tg3__b64_decode.params = [0, 1, 2, 3] := rfl
  have htake : List.take input.length (List.drop (uo + ds) blk) = input := by rw [hinlen, hin]
  have hboundin : (uo + ds) + input.length ≤ blk.length := by omega
  by_cases hz : input.length = 0
  · have hR : R = (none, [], A1) := by simp only [R, hz, if_true]
    rw [hR]
    obtain ⟨sE, hE, hsE⟩ := b64_decode_empty_correct
      (loc := frameLocals Gen.tg3__b64_decode.params
        [.ptr ub (uo + ds), .int IntTy.u64 dl, .ptr obp oop, .ptr ap 0])
      (m := m3) (ub := ub) (uo := uo + ds) (obp := obp) (oop := oop)
      (blk := blk) (olblk := olblk) (input := input)
      (h0 := by simpa [hp] using frameLocals4_0 _ _ _ _)
      (h1 := b64_callee_h1 l3 m3 ub uo ds obp oop ap dl input hinlen)
      (h2 := by simpa [hp] using frameLocals4_2 _ _ _ _)
      hm_u htake hboundin hm_o ho hz
    have hcall := ExS.call_dst (d := 10) (f := 52) (fn := Gen.tg3__b64_decode)
      (args := [.load .ptr (.field (.var 6) 0),
        .load (.int IntTy.u64) (.field (.var 6) 8), .var 3, .var 0])
      (s := ⟨l3, m3, false⟩) (v := .null) hargs rfl rfl hE
    rw [hsE] at hcall
    let m' := m3.upd obp (splice olblk oop (encodeLE 8 0))
    have hret : ExS Gen.prog ⟨l3.upd 10 .null, m', false⟩ (.ret (some (.var 10)))
        (.ret (some .null)) ⟨l3.upd 10 .null, m', false⟩ :=
      ExS.ret (EvE.var (by simp [Locals.upd]))
    refine ⟨l3.upd 10 .null, m', by simpa [duB64Tail, duB64Call, resVal] using ExS.seq hcall hret,
      hA.upd_foreign hm_o hob_f.1 hob_f.2.1 hob_f.2.2, ArenaKeep.upd_foreign hob_f.2.2,
      fun x _ _ _ hx => by simp [m', Mem.upd, hx], by simp [m', Mem.upd], fun b o h => by cases h⟩
  · have hlen3 : input.length * 3 < 18446744073709551616 := by omega
    obtain ⟨lc', m', hB, hA', hK, hFr, hOb, hData⟩ := b64_decode_arena
      (frameLocals Gen.tg3__b64_decode.params
        [.ptr ub (uo + ds), .int IntTy.u64 dl, .ptr obp oop, .ptr ap 0])
      m3 ub (uo + ds) obp oop ap blk olblk input A1
      (by simpa [hp] using frameLocals4_0 _ _ _ _)
      (b64_callee_h1 l3 m3 ub uo ds obp oop ap dl input hinlen)
      (by simpa [hp] using frameLocals4_2 _ _ _ _)
      (by simpa [hp] using frameLocals4_3 _ _ _ _)
      hA hm_u htake hboundin (by omega) hlen3 hz hm_o ho hub_f hob_f
    have hcall := ExS.call_dst (d := 10) (f := 52) (fn := Gen.tg3__b64_decode)
      (args := [.load .ptr (.field (.var 6) 0),
        .load (.int IntTy.u64) (.field (.var 6) 8), .var 3, .var 0])
      (s := ⟨l3, m3, false⟩) hargs rfl rfl hB
    let n := GlTF.B64.decodedLen (GlTF.B64.trimLenFrom input input.length) + 1
    have hret : ∀ v, ExS Gen.prog ⟨l3.upd 10 v, m', false⟩ (.ret (some (.var 10)))
        (.ret (some v)) ⟨l3.upd 10 v, m', false⟩ :=
      fun v => ExS.ret (EvE.var (by simp [Locals.upd]))
    have hex : ExS Gen.prog ⟨l3, m3, false⟩ duB64Tail (.ret (some (resVal (A1.alloc n).1)))
        ⟨l3.upd 10 (resVal (A1.alloc n).1), m', false⟩ := by
      simpa [duB64Tail, duB64Call] using ExS.seq hcall (hret _)
    cases hr : (A1.alloc n).1 with
    | none =>
      have hR : R = (none, [], (A1.alloc n).2) := by
        simp only [R, hz, if_false]; rw [hr]
      rw [hR]
      rw [hr] at hex hOb
      exact ⟨_, m', hex, hA', hK, hFr, hOb, fun b o h => by cases h⟩
    | some p =>
      have hR : R = (some p, GlTF.B64.decode (GlTF.B64.trimPad input), (A1.alloc n).2) := by
        simp only [R, hz, if_false]; rw [hr]
      rw [hR]
      rw [hr] at hex hOb
      refine ⟨_, m', hex, hA', hK, hFr, hOb, fun b o h => hData b o (by rw [hr]; exact h)⟩

/-- **`tg3__decode_data_uri` refines `DataUri.decode`.**  The result pointer,
    `*out_len`, the decoded bytes, the media-type buffer and the arena after the
    call are those of the spec; memory outside the arena, `*out_len` and the
    media-type buffer is unchanged, and so are bytes already handed out. -/
theorem decode_data_uri_arena
    (loc : Locals) (m : Mem) (ap ub uo len obp oop mb mo cap : Nat) (A : Arena)
    (blk olblk mblk : Block)
    (h0 : loc 0 = some (.ptr ap 0))
    (h1 : loc 1 = some (.ptr ub uo))
    (h2 : loc 2 = some (.int IntTy.u32 len))
    (h3 : loc 3 = some (.ptr obp oop))
    {mv : Val} (h4 : loc 4 = some mv) (hmv : mv = .ptr mb mo ∨ (mv = .null ∧ cap = 0))
    (h5 : loc 5 = some (.int IntTy.u64 cap))
    (hA : ArenaAt m ap A)
    (hm_u : m ub = some blk) (hm_o : m obp = some olblk) (hm_m : m mb = some mblk)
    (hlit : m 4096 = some Gen.literals)
    (hub_f : ub ≠ ap ∧ ub ≠ allocMetaBlockId ∧ ub ∉ ids A)
    (hob_f : obp ≠ ap ∧ obp ≠ allocMetaBlockId ∧ obp ∉ ids A)
    (hmb_f : mb ≠ ap ∧ mb ≠ allocMetaBlockId ∧ mb ∉ ids A)
    (hlit_f : 4096 ≠ ap ∧ 4096 ∉ ids A)
    (hdisj_mb_u : mb ≠ ub) (hdisj_mb_o : mb ≠ obp)
    (hub32 : ub < 4294967296)
    (hlen32 : len < 4294967296) (hub : uo + len ≤ blk.length)
    (huo_len : uo + len < 4294967295)
    (ho : oop + 8 ≤ olblk.length)
    (hcap64 : cap < 18446744073709551616)
    (hcap_room : mo + cap ≤ mblk.length) :
    let d := List.take len (List.drop uo blk)
    let R := DataUri.decode A d len
    ∃ lc' m', ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3__decode_data_uri.body
        (.ret (some (resVal R.1))) ⟨lc', m', false⟩ ∧
      ArenaAt m' ap R.2.2 ∧ ArenaKeep m m' A ∧
      (∀ x, x ≠ ap → x ≠ allocMetaBlockId → x ∉ ids R.2.2 → x ≠ obp → x ≠ mb → m' x = m x) ∧
      m' obp = some (splice olblk oop (encodeLE 8 R.2.1.length)) ∧
      m' mb = some (match DataUri.mimeOut A d len cap with
        | none => mblk
        | some bs => splice mblk mo bs) ∧
      (∀ b o, R.1 = some (b, o) → ∃ ob, m' b = some ob ∧ o + R.2.1.length ≤ ob.length ∧
        (ob.drop o).take R.2.1.length = R.2.1) := by
  intro d R
  have hlitm : (4096 : Nat) ≠ allocMetaBlockId := by decide
  -- the 80-byte parse result
  have hargsA : EvArgs Gen.prog ⟨loc, m, false⟩ [.var 0, .const (.int IntTy.u64 80)]
      [.ptr ap 0, .int IntTy.u64 80] :=
    EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.const _) EvArgs.nil)
  obtain ⟨m1, hx1, hA1, hF1⟩ := arena_alloc_call loc m 6 _ ap 80 A hA hargsA (by decide)
  let A1 := (A.alloc 80).2
  have hub1 : ub ∉ ids A1 := alloc_foreign hA hm_u hub_f.2.2 hub_f.2.1
  have hob1 : obp ∉ ids A1 := alloc_foreign hA hm_o hob_f.2.2 hob_f.2.1
  have hmb1 : mb ∉ ids A1 := alloc_foreign hA hm_m hmb_f.2.2 hmb_f.2.1
  have hlit1 : 4096 ∉ ids A1 := alloc_foreign hA hlit hlit_f.2 hlitm
  have hm1_u : m1 ub = some blk := by rw [hF1.1 ub hub_f.1 hub_f.2.1 hub1]; exact hm_u
  have hm1_o : m1 obp = some olblk := by rw [hF1.1 obp hob_f.1 hob_f.2.1 hob1]; exact hm_o
  have hm1_m : m1 mb = some mblk := by rw [hF1.1 mb hmb_f.1 hmb_f.2.1 hmb1]; exact hm_m
  have hm1_lit : m1 4096 = some Gen.literals := by
    rw [hF1.1 4096 hlit_f.1 hlitm hlit1]; exact hlit
  have hAlloc : ExS Gen.prog ⟨loc, m, false⟩ duAlloc .normal
      ⟨loc.upd 6 (resVal (A.alloc 80).1), m1, false⟩ := hx1
  have hfront : ∀ r s', ExS Gen.prog ⟨loc.upd 6 (resVal (A.alloc 80).1), m1, false⟩ duRest r s' →
      ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3__decode_data_uri.body r s' := by
    intro r s' h; rw [decode_data_uri_body_eq]; exact ExS.seq hAlloc h
  cases hr1 : (A.alloc 80).1 with
  | none =>
    have hst : A1 = A := alloc_none_state hr1
    have hR : R = (none, [], A) := by simp only [R, DataUri.decode, hr1]
    have hMo : DataUri.mimeOut A d len cap = none := by simp only [DataUri.mimeOut, hr1]
    rw [hR, hMo]
    rw [hr1] at hfront
    let lA := loc.upd 6 (resVal none)
    have h3A : lA 3 = some (.ptr obp oop) := by simp [lA, Locals.upd, h3]
    have hstore := exs_store_u64_zero_at lA m1 3 obp oop olblk h3A hm1_o ho
    let m' := m1.upd obp (splice olblk oop (encodeLE 8 0))
    have hRest : ExS Gen.prog ⟨lA, m1, false⟩ duRest (.ret (some .null)) ⟨lA, m', false⟩ := by
      unfold duRest
      exact ExS.seq_ret (ExS.ite (bc := true)
        (truthy_not_null_var lA m1 false 6 (by simp [lA, Locals.upd, resVal]))
        (truthy_boolVal true) (ExS.seq hstore (ExS.ret (EvE.const _))))
    have hA1' : ArenaAt m1 ap A := by rw [← hst]; exact hA1
    refine ⟨lA, m', by simpa [resVal] using hfront _ _ hRest, ?_, ?_, ?_, by simp [m', Mem.upd], ?_,
      fun b o h => by cases h⟩
    · exact hA1'.upd_foreign hm1_o hob_f.1 hob_f.2.1 hob_f.2.2
    · exact hF1.keep.comp (ArenaKeep.upd_foreign hob_f.2.2)
    · intro x hx1 hx2 hx3 hx4 _
      simp only [m', Mem.upd, hx4, if_false]
      exact hF1.1 x hx1 hx2 (by show x ∉ ids A1; rw [hst]; exact hx3)
    · simp [m', Mem.upd, hdisj_mb_o, hm1_m]
  | some p =>
    obtain ⟨rb, ro⟩ := p
    obtain ⟨outblk, hm1_rb, hro32, hro80, -, hrb_ids, hrb_ap, hrb_meta⟩ := alloc_region hA1 hr1
    have hub_rb : ub ≠ rb := fun e => hub1 (e ▸ hrb_ids)
    have hob_rb : obp ≠ rb := fun e => hob1 (e ▸ hrb_ids)
    have hmb_rb : mb ≠ rb := fun e => hmb1 (e ▸ hrb_ids)
    have hlit_rb : rb ≠ 4096 := fun e => hlit1 (e ▸ hrb_ids)
    rw [hr1] at hfront
    let lA := loc.upd 6 (.ptr rb ro)
    have hlA : loc.upd 6 (resVal (some (rb, ro))) = lA := rfl
    rw [hlA] at hfront
    -- parse
    let pr := GlTF.B64.parseDataUri d len
    let pb := parseResultBlock outblk ro ub uo pr
    let m2 := m1.upd rb pb
    have hp3 : Gen.tg3__parse_data_uri.params = [0, 1, 2] := rfl
    obtain ⟨locF, hF⟩ := parse_data_uri_ptr_correct
      (loc := frameLocals Gen.tg3__parse_data_uri.params
        [.ptr ub uo, .int IntTy.u32 len, .ptr rb ro])
      (m := m1) (ub := ub) (uo := uo) (len := len) (rb := rb) (roff := ro)
      (blk := blk) (rblk := outblk)
      (h0 := by rw [hp3]; exact frameLocals3_0 _ _ _)
      (h1 := by rw [hp3]; exact frameLocals3_1 _ _ _)
      (h2 := by rw [hp3]; exact frameLocals3_2 _ _ _)
      hm1_u hm1_rb hm1_lit hub_rb hlit_rb hlen32 hub (by omega)
    have hargsParse : EvArgs Gen.prog ⟨lA, m1, false⟩ [.var 1, .var 2, .var 6]
        [.ptr ub uo, .int IntTy.u32 len, .ptr rb ro] := by
      refine EvArgs.cons (EvE.var (by simp [lA, Locals.upd, h1])) ?_
      refine EvArgs.cons (EvE.var (by simp [lA, Locals.upd, h2])) ?_
      exact EvArgs.cons (EvE.var (by simp [lA, Locals.upd])) EvArgs.nil
    let lP := lA.upd 9 (.int IntTy.i32 pr.code)
    have hParse : ExS Gen.prog ⟨lA, m1, false⟩ duParseCall .normal ⟨lP, m2, false⟩ := by
      have hc := ExS.call_dst (d := 9) (f := 39) (fn := Gen.tg3__parse_data_uri)
        (args := [.var 1, .var 2, .var 6]) (vs := [.ptr ub uo, .int IntTy.u32 len, .ptr rb ro])
        (v := .int IntTy.i32 pr.code) hargsParse rfl rfl hF
      simpa [duParseCall, lP, m2, pb, pr, d] using hc
    have hIte6 : ExS Gen.prog ⟨lA, m1, false⟩
        (.ite (.un .lnot IntTy.i32 (.var 6)) duFailBranch .skip) .normal ⟨lA, m1, false⟩ :=
      ExS.ite (bc := false) (truthy_not_ptr_var lA m1 false 6 rb ro (by simp [lA, Locals.upd]))
        (truthy_boolVal false) ExS.skip
    have hagree : Agree outblk pb ro :=
      parseResultBlock_agree outblk ro ub uo pr hro80 (fun mime h => parseDataUri_mime_len h)
    have hA2 : ArenaAt m2 ap A1 := hA1.upd_agree hrb_ids hm1_rb (hagree.mono hro32)
    have hK2 : ArenaKeep m m2 A :=
      hF1.keep.comp (ArenaKeep.upd_agree hm1_rb hagree (alloc_fresh_slice hA hr1))
    have hm2_u : m2 ub = some blk := by simp [m2, Mem.upd, hub_rb, hm1_u]
    have hm2_o : m2 obp = some olblk := by simp [m2, Mem.upd, hob_rb, hm1_o]
    have hm2_m : m2 mb = some mblk := by simp [m2, Mem.upd, hmb_rb, hm1_m]
    have hm2_r : m2 rb = some pb := by simp [m2, Mem.upd]
    have hfr2 : ∀ x, x ≠ ap → x ≠ allocMetaBlockId → x ∉ ids A1 → m2 x = m x := by
      intro x a b c
      have : x ≠ rb := fun e => c (e ▸ hrb_ids)
      simp only [m2, Mem.upd, this, if_false]; exact hF1.1 x a b c
    have hpre : ∀ r s', ExS Gen.prog ⟨lP, m2, false⟩
        (.seq (.ite (.un .lnot IntTy.i32 (.var 9)) duFailBranch .skip) duMimeTail) r s' →
        ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3__decode_data_uri.body r s' := by
      intro r s' h
      have hAl : ExS Gen.prog ⟨loc, m, false⟩ duAlloc .normal ⟨lA, m1, false⟩ := by
        rw [hr1] at hAlloc; exact hAlloc
      rw [decode_data_uri_body_ok_shape]
      exact ExS.seq hAl (ExS.seq hIte6 (ExS.seq hParse h))
    have hq : GlTF.B64.parseDataUri d len = pr := rfl
    by_cases hok : ∃ mime ds dl, pr = .ok mime ds dl
    · obtain ⟨mime, ds, dl, hpr⟩ := hok
      obtain ⟨hmlen, hdsdl, hds⟩ := parseDataUri_ok_props (hq.trans hpr)
      have hcode : pr.code = 1 := by rw [hpr]; rfl
      obtain ⟨sl0, sl8, sl16, slen, -⟩ := parseResultBlock_ok_slices outblk ro ub uo ds dl mime
        hro80 hmlen
      have hpb : pb = parseResultBlock outblk ro ub uo (.ok mime ds dl) := by
        simp only [pb, hpr]
      rw [← hpb] at sl0 sl8 sl16 slen
      have hIte9 : ExS Gen.prog ⟨lP, m2, false⟩
          (.ite (.un .lnot IntTy.i32 (.var 9)) duFailBranch .skip) .normal ⟨lP, m2, false⟩ := by
        have h9 : lP 9 = some (.int IntTy.i32 1) := by simp [lP, Locals.upd, hcode]
        refine ExS.ite (bc := false) (EvE.un (EvE.var h9) ?_)
          (truthy_boolVal false) ExS.skip
        simp [evalUn, truthy, boolVal]
      let input := List.take dl (List.drop (uo + ds) blk)
      have hpay : DataUri.payload d ds dl = input := payload_eq blk uo len ds dl hdsdl
      let Rt : Option (Nat × Nat) × List UInt8 × Arena :=
        if input.length = 0 then (none, [], A1)
        else
          let n := GlTF.B64.decodedLen (GlTF.B64.trimLenFrom input input.length) + 1
          match (A1.alloc n).1 with
          | none => (none, [], (A1.alloc n).2)
          | some p => (some p, GlTF.B64.decode (GlTF.B64.trimPad input), (A1.alloc n).2)
      have hR : R = Rt := by
        simp only [R, DataUri.decode, hr1]
        rw [hq, hpr]
        simp only [hpay]; rfl
      have hMo : DataUri.mimeOut A d len cap =
          (if 0 < cap then some (DataUri.mimeCopy mime cap) else none) := by
        simp only [DataUri.mimeOut, hr1]
        rw [hq, hpr]
      rw [hR, hMo]
      have hsubR : ∀ x ∈ ids A1, x ∈ ids Rt.2.2 := by
        intro x hx
        simp only [Rt]
        split
        · exact hx
        · split <;> exact ids_alloc_sub A1 _ x hx
      -- common tail, from the state after the media-type copy
      have tail : ∀ (l3 : Locals) (m3 : Mem) (mb3 : Block),
          ExS Gen.prog ⟨lP, m2, false⟩ (.ite duMimeCond duMimeBody .skip) .normal ⟨l3, m3, false⟩ →
          l3 0 = some (.ptr ap 0) → l3 3 = some (.ptr obp oop) → l3 6 = some (.ptr rb ro) →
          ArenaAt m3 ap A1 → ArenaKeep m m3 A →
          (∀ x, x ≠ ap → x ≠ allocMetaBlockId → x ∉ ids A1 → x ≠ mb → m3 x = m x) →
          m3 ub = some blk → m3 rb = some pb → m3 obp = some olblk → m3 mb = some mb3 →
          ∃ lc' m', ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3__decode_data_uri.body
              (.ret (some (resVal Rt.1))) ⟨lc', m', false⟩ ∧
            ArenaAt m' ap Rt.2.2 ∧ ArenaKeep m m' A ∧
            (∀ x, x ≠ ap → x ≠ allocMetaBlockId → x ∉ ids Rt.2.2 → x ≠ obp → x ≠ mb →
              m' x = m x) ∧
            m' obp = some (splice olblk oop (encodeLE 8 Rt.2.1.length)) ∧
            m' mb = some mb3 ∧
            (∀ b o, Rt.1 = some (b, o) → ∃ ob, m' b = some ob ∧ o + Rt.2.1.length ≤ ob.length ∧
              (ob.drop o).take Rt.2.1.length = Rt.2.1) := by
        intro l3 m3 mb3 hMime l30 l33 l36 hA3 hK3 hfr3 hm3u hm3r hm3o hm3m
        obtain ⟨lc', m', hT, hA', hK', hFr', hOb', hData'⟩ := du_tail l3 m3 ap ub uo ds dl obp oop
          rb ro A1 blk pb olblk input rfl l30 l33 l36 hA3 hm3u hm3r hm3o (by omega) sl0 sl8 hub32
          (by omega) (by omega) (by omega) ho ⟨hub_f.1, hub_f.2.1, hub1⟩ ⟨hob_f.1, hob_f.2.1, hob1⟩
        have hmbR : mb ∉ ids Rt.2.2 := by
          simp only [Rt]
          split
          · exact hmb1
          · split <;> exact alloc_foreign hA3 hm3m hmb1 hmb_f.2.1
        refine ⟨lc', m', hpre _ _ (ExS.seq hIte9 (ExS.seq hMime hT)), hA',
          hK3.trans hK' (alloc_sub A 80), fun x a b c d e => ?_, hOb', ?_, hData'⟩
        · rw [hFr' x a b c d]
          exact hfr3 x a b (fun hx => c (hsubR x hx)) e
        · rw [hFr' mb hmb_f.1 hmb_f.2.1 hmbR hdisj_mb_o]; exact hm3m
      have h4P : lP 4 = some mv := by simp [lP, lA, Locals.upd, h4]
      have h5P : lP 5 = some (.int IntTy.u64 cap) := by simp [lP, lA, Locals.upd, h5]
      have h6P : lP 6 = some (.ptr rb ro) := by simp [lP, lA, Locals.upd]
      by_cases hcap : 0 < cap
      · obtain rfl : mv = .ptr mb mo := hmv.resolve_right (fun h => by omega)
        simp only [hcap, if_true]
        have hcopy := decode_data_uri_mime_copy lP m2 rb ro mb mo cap pb mblk mime h4P h5P h6P
          hm2_r hm2_m (Ne.symm hmb_rb) (by omega) sl16 hmlen hcap hcap64 hcap_room
        dsimp only at hcopy
        let cl := if firstZero mime ≥ cap then cap - 1 else firstZero mime
        let l3 := (lP.upd 7 (.int IntTy.u64 cl)).upd 8 (.int IntTy.u64 cl)
        let mbn := splice mblk mo (mime.take cl ++ [0])
        let m3 := m2.upd mb mbn
        have hMime : ExS Gen.prog ⟨lP, m2, false⟩ (.ite duMimeCond duMimeBody .skip) .normal
            ⟨l3, m3, false⟩ :=
          ExS.ite (bc := true) (evMimeCond_true lP m2 false mb mo cap h4P h5P hcap hcap64)
            (truthy_boolVal true) hcopy
        have hmbn : mbn = splice mblk mo (DataUri.mimeCopy mime cap) := by
          simp only [mbn, cl, DataUri.mimeCopy, firstZero_eq_spec]
        have := tail l3 m3 mbn hMime (by simp [l3, lP, lA, Locals.upd, h0])
          (by simp [l3, lP, lA, Locals.upd, h3]) (by simp [l3, lP, lA, Locals.upd])
          (hA2.upd_foreign hm2_m hmb_f.1 hmb_f.2.1 hmb1)
          (hK2.comp (ArenaKeep.upd_foreign hmb_f.2.2))
          (fun x a b c d => by simp only [m3, Mem.upd, d, if_false]; exact hfr2 x a b c)
          (by simp [m3, Mem.upd, Ne.symm hdisj_mb_u, hm2_u]) (by simp [m3, Mem.upd, Ne.symm hmb_rb, hm2_r])
          (by simp [m3, Mem.upd, Ne.symm hdisj_mb_o, hm2_o]) (by simp [m3, Mem.upd])
        rw [hmbn] at this
        exact this
      · simp only [hcap, if_false]
        have hc0 : cap = 0 := by omega
        have hMime : ExS Gen.prog ⟨lP, m2, false⟩ (.ite duMimeCond duMimeBody .skip) .normal
            ⟨lP, m2, false⟩ :=
          ExS.ite (bc := false) (by
              rcases hmv with rfl | ⟨rfl, _⟩
              · exact evMimeCond_false_cap0 lP m2 false mb mo h4P (by rw [← hc0]; exact h5P)
              · exact EvE.land_false (EvE.var h4P) rfl)
            (truthy_boolVal false) ExS.skip
        exact tail lP m2 mblk hMime (by simp [lP, lA, Locals.upd, h0])
          (by simp [lP, lA, Locals.upd, h3]) h6P hA2 hK2
          (fun x a b c _ => hfr2 x a b c) hm2_u hm2_r hm2_o hm2_m
    · -- the parse failed
      have hcode : pr.code = 0 := by
        cases hp : pr with
        | ok mime ds dl => exact absurd ⟨mime, ds, dl, hp⟩ hok
        | _ => rfl
      have hR : R = (none, [], A1) := by
        simp only [R, DataUri.decode, hr1]
        rw [hq]
        cases hp : pr with
        | ok mime ds dl => exact absurd ⟨mime, ds, dl, hp⟩ hok
        | _ => rfl
      have hMo : DataUri.mimeOut A d len cap = none := by
        simp only [DataUri.mimeOut, hr1]
        rw [hq]
        cases hp : pr with
        | ok mime ds dl => exact absurd ⟨mime, ds, dl, hp⟩ hok
        | _ => rfl
      rw [hR, hMo]
      have h3P : lP 3 = some (.ptr obp oop) := by simp [lP, lA, Locals.upd, h3]
      have hstore := exs_store_u64_zero_at lP m2 3 obp oop olblk h3P hm2_o ho
      let m' := m2.upd obp (splice olblk oop (encodeLE 8 0))
      have hIte9 : ExS Gen.prog ⟨lP, m2, false⟩
          (.ite (.un .lnot IntTy.i32 (.var 9)) duFailBranch .skip) (.ret (some .null))
          ⟨lP, m', false⟩ := by
        have h9 : lP 9 = some (.int IntTy.i32 0) := by simp [lP, Locals.upd, hcode]
        refine ExS.ite (bc := true) (EvE.un (EvE.var h9) ?_)
          (truthy_boolVal true) (ExS.seq hstore (ExS.ret (EvE.const _)))
        simp [evalUn, truthy, boolVal]
      refine ⟨lP, m', by simpa [resVal] using hpre _ _ (ExS.seq_ret hIte9), ?_, ?_, ?_,
        by simp [m', Mem.upd], ?_, fun b o h => by cases h⟩
      · exact hA2.upd_foreign hm2_o hob_f.1 hob_f.2.1 hob1
      · exact hK2.comp (ArenaKeep.upd_foreign hob_f.2.2)
      · intro x a b c e _
        simp only [m', Mem.upd, e, if_false]; exact hfr2 x a b c
      · simp [m', Mem.upd, hdisj_mb_o, hm2_m]

end GlTF.C.Proofs
