/-
  T3: `tg3__b64_trim_len` (strip trailing '=' padding) refines
  `GlTF.B64.trimLenFrom`, plus the spec facts that make the arena-allocated
  buffer in `tg3__b64_decode` exact:

  * `decode_trimPad`: padding does not change the decoded bytes;
  * `decode_length_le`: the decoded output never exceeds `decodedLen`, so
    `tg3__b64_decode_into` with `out_cap = decodedLen` never truncates.
-/
import GlTF.C.Proofs.T3Data
namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Glb
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def trimIdx : Expr :=
  .bin .sub (some IntTy.u64) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.u32 1)))

def trimCond : Expr :=
  .land (.bin .gt (some IntTy.u64) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.u32 0))))
    (.bin .eq (some IntTy.i32)
      (.cast IntTy.i32 (.load (.int IntTy.i8) (.index (.var 0) trimIdx 1)))
      (.const (.int IntTy.i32 61)))

theorem trimLoop_eq : Gen.tg3__b64_trim_len_loop0 =
    .loop (.ite trimCond (.set 2 trimIdx) .brk) .skip := rfl

theorem evTrimIdx (loc : Locals) (m : Mem) (ro : Bool) (n : Nat)
    (h2 : loc 2 = some (.int IntTy.u64 (n + 1)))
    (hn : n + 1 < 18446744073709551616) :
    EvE Gen.prog ⟨loc, m, ro⟩ trimIdx (.int IntTy.u64 n) := by
  have h := evalBin_sub_u64 (n + 1) 1 hn (by decide)
  simp only [show 1 ≤ n + 1 from by omega, if_true, Nat.add_sub_cancel] at h
  exact EvE.bin (EvE.var h2) (EvE.cast (EvE.const _) (evalCast_u64_u32 1 (by decide))) h

theorem evTrimEq61 (loc : Locals) (m : Mem) (ro : Bool) (ub uo n : Nat)
    (blk : Block) (b : UInt8)
    (h0 : loc 0 = some (.ptr ub uo))
    (h2 : loc 2 = some (.int IntTy.u64 (n + 1)))
    (hn : n + 1 < 18446744073709551616)
    (hm : m ub = some blk) (ho : uo + n < blk.length)
    (hb : blk[uo + n]? = some b) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .eq (some IntTy.i32)
        (.cast IntTy.i32 (.load (.int IntTy.i8) (.index (.var 0) trimIdx 1)))
        (.const (.int IntTy.i32 61)))
      (boolVal (decide (b.toNat = 61))) := by
  have hptr : EvE Gen.prog ⟨loc, m, ro⟩ (.index (.var 0) trimIdx 1) (.ptr ub (uo + n)) :=
    evIndexCharPtr loc m ro ub uo n trimIdx blk h0 (evTrimIdx loc m ro n h2 hn) hm (by omega)
  have hld : EvE Gen.prog ⟨loc, m, ro⟩
      (.load (.int IntTy.i8) (.index (.var 0) trimIdx 1)) (.int IntTy.i8 b.toNat) :=
    EvE.load hptr (load_i8_byte m ub blk (uo + n) b hm ho hb)
  have hcast := EvE.cast hld (evalCast_i32_i8 b.toNat (UInt8.toNat_lt b))
  let rep := IntTy.wrap IntTy.i32 (IntTy.toInt IntTy.i8 b.toNat)
  have hlt : rep < 4294967296 := by
    have := wrap_lt IntTy.i32 (IntTy.toInt IntTy.i8 b.toNat)
    simpa [IntTy.modulus, IntTy.i32, rep] using this
  have heq := evalBin_eq_i32 rep 61 hlt (by decide)
  have hrep : rep = 61 ↔ b.toNat = 61 := by
    have hw := int32_wrap_i8_value b.toNat (UInt8.toNat_lt b)
    simp only [rep, hw]
    by_cases hb128 : b.toNat < 128
    · rw [if_pos hb128]
    · rw [if_neg hb128]
      constructor <;> intro h <;> omega
  have hdec : decide (rep = 61) = decide (b.toNat = 61) := by
    by_cases h : b.toNat = 61
    · simp [h, hrep.mpr h]
    · have h' : rep ≠ 61 := fun hr => h (hrep.mp hr)
      simp [h, h']
  refine EvE.bin hcast (EvE.const _) ?_
  rw [heq]
  simp only [hdec]

theorem trimLoop_exs (m : Mem) (ro : Bool) (ub uo len : Nat) (blk d : Block)
    (hm : m ub = some blk)
    (hd : List.take len (List.drop uo blk) = d) (hdlen : d.length = len)
    (hbound : uo + len ≤ blk.length) (hlen64 : len < 18446744073709551616) :
    ∀ n (loc : Locals), n ≤ len →
      loc 0 = some (.ptr ub uo) → loc 2 = some (.int IntTy.u64 n) →
      ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__b64_trim_len_loop0 .normal
        ⟨loc.upd 2 (.int IntTy.u64 (GlTF.B64.trimLenFrom d n)), m, ro⟩ := by
  intro n
  induction n with
  | zero =>
    intro loc _ h0 h2
    have hgt : EvE Gen.prog ⟨loc, m, ro⟩
        (.bin .gt (some IntTy.u64) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.u32 0))))
        (boolVal (decide (0 > 0))) :=
      EvE.bin (EvE.var h2) (EvE.cast (EvE.const _) (evalCast_u64_u32 0 (by decide)))
        (evalBin_gt_u64 0 0 (by decide) (by decide))
    have hc : EvE Gen.prog ⟨loc, m, ro⟩ trimCond (boolVal false) :=
      EvE.land_false hgt (by rw [truthy_boolVal]; rfl)
    rw [trimLoop_eq, GlTF.B64.trimLenFrom, Locals.upd_of_eq loc 2 _ h2]
    exact ExS.loop_brk (ExS.ite (bc := false) hc (truthy_boolVal false) ExS.brk)
  | succ n ih =>
    intro loc hle h0 h2
    have hn64 : n + 1 < 18446744073709551616 := by omega
    have hdn : n < d.length := by omega
    have hbyte : blk[uo + n]? = some d[n] := by
      have h1 := getElem?_take_drop_slice hd (by omega : n < len)
      rw [List.getElem?_eq_getElem hdn] at h1
      exact h1
    have hgt : EvE Gen.prog ⟨loc, m, ro⟩
        (.bin .gt (some IntTy.u64) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.u32 0))))
        (boolVal (decide (n + 1 > 0))) :=
      EvE.bin (EvE.var h2) (EvE.cast (EvE.const _) (evalCast_u64_u32 0 (by decide)))
        (evalBin_gt_u64 (n + 1) 0 hn64 (by decide))
    have hgtT : truthy (boolVal (decide (n + 1 > 0))) = .ok true := by
      rw [truthy_boolVal]; simp
    have heq := evTrimEq61 loc m ro ub uo n blk d[n] h0 h2 hn64 hm (by omega) hbyte
    have hspec : GlTF.B64.trimLenFrom d (n + 1) =
        if d[n]? = some 0x3d then GlTF.B64.trimLenFrom d n else n + 1 := rfl
    by_cases h61 : d[n].toNat = 61
    · -- padding: n := n - 1, continue
      have hd61 : d[n] = 0x3d := by
        have hof : UInt8.ofNat d[n].toNat = d[n] := u8_ofNat_toNat d[n]
        rw [h61] at hof; exact hof.symm
      have hc : EvE Gen.prog ⟨loc, m, ro⟩ trimCond (boolVal true) := by
        have := EvE.land_true hgt hgtT heq (truthy_boolVal _)
        simpa [trimCond, h61] using this
      let loc' := loc.upd 2 (.int IntTy.u64 n)
      have hset : ExS Gen.prog ⟨loc, m, ro⟩ (.ite trimCond (.set 2 trimIdx) .brk) .normal
          ⟨loc', m, ro⟩ :=
        ExS.ite (bc := true) hc (truthy_boolVal true)
          (ExS.set (evTrimIdx loc m ro n h2 hn64))
      have hrec := ih loc' (by omega) (by simp [loc', Locals.upd, h0]) (by simp [loc', Locals.upd])
      have hupd : loc'.upd 2 (.int IntTy.u64 (GlTF.B64.trimLenFrom d n)) =
          loc.upd 2 (.int IntTy.u64 (GlTF.B64.trimLenFrom d n)) := by
        funext k; simp [loc', Locals.upd]; split <;> rfl
      rw [hupd] at hrec
      rw [hspec, List.getElem?_eq_getElem hdn, hd61, if_pos rfl, trimLoop_eq]
      rw [trimLoop_eq] at hrec
      exact ExS.loop_next hset (Or.inl rfl) ExS.skip hrec
    · have hc : EvE Gen.prog ⟨loc, m, ro⟩ trimCond (boolVal false) :=
        EvE.land_true hgt hgtT heq (by rw [truthy_boolVal]; simp [h61])
      have hne : d[n]? ≠ some 0x3d := by
        rw [List.getElem?_eq_getElem hdn]; intro h
        apply h61; rw [Option.some.inj h]; rfl
      rw [hspec, if_neg hne, Locals.upd_of_eq loc 2 _ h2, trimLoop_eq]
      exact ExS.loop_brk (ExS.ite (bc := false) hc (truthy_boolVal false) ExS.brk)

/-- **`tg3__b64_trim_len` refines `B64.trimLenFrom`.** For every input, no
    UB, terminates, memory unchanged, and the result is the length of the
    input without its trailing `'='` padding. -/
theorem b64_trim_len_correct (loc : Locals) (m : Mem) (ro : Bool)
    (ub uo : Nat) (blk : Block) (input : List UInt8)
    (h0 : loc 0 = some (.ptr ub uo))
    (h1 : loc 1 = some (.int IntTy.u64 input.length))
    (hm : m ub = some blk)
    (hbound : uo + input.length ≤ blk.length)
    (htake : List.take input.length (List.drop uo blk) = input)
    (hlen64 : input.length < 18446744073709551616) :
    ∃ s', ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__b64_trim_len.body
      (.ret (some (.int IntTy.u64 (GlTF.B64.trimLenFrom input input.length)))) s' ∧
      s'.mem = m := by
  let l2 := loc.upd 2 (.int IntTy.u64 input.length)
  have hs : ExS Gen.prog ⟨loc, m, ro⟩ (.set 2 (.var 1)) .normal ⟨l2, m, ro⟩ :=
    ExS.set (EvE.var h1)
  have hL := trimLoop_exs m ro ub uo input.length blk input hm htake rfl hbound hlen64
    input.length l2 (Nat.le_refl _) (by simp [l2, Locals.upd, h0]) (by simp [l2, Locals.upd])
  let l3 := l2.upd 2 (.int IntTy.u64 (GlTF.B64.trimLenFrom input input.length))
  have hr : ExS Gen.prog ⟨l3, m, ro⟩ (.ret (some (.var 2)))
      (.ret (some (.int IntTy.u64 (GlTF.B64.trimLenFrom input input.length)))) ⟨l3, m, ro⟩ :=
    ExS.ret (EvE.var (by simp [l3, Locals.upd]))
  exact ⟨_, ExS.seq hs (ExS.seq hL hr), rfl⟩

/-! ## Spec facts about padding and output length -/

theorem trimLenFrom_le (cs : List UInt8) : ∀ n, GlTF.B64.trimLenFrom cs n ≤ n
  | 0 => by simp [GlTF.B64.trimLenFrom]
  | n + 1 => by
    simp only [GlTF.B64.trimLenFrom]
    split
    · have := trimLenFrom_le cs n; omega
    · exact Nat.le_refl _

/-- Every byte dropped by the trim is `'='`. -/
theorem trimLenFrom_drop (cs : List UInt8) : ∀ n, n ≤ cs.length →
    ∀ k, GlTF.B64.trimLenFrom cs n ≤ k → k < n → cs[k]? = some 0x3d
  | 0, _, k, _, hk => by omega
  | n + 1, hn, k, hle, hk => by
    simp only [GlTF.B64.trimLenFrom] at hle
    split at hle
    · rename_i hpad
      by_cases hkn : k = n
      · subst hkn; exact hpad
      · exact trimLenFrom_drop cs n (by omega) k hle (by omega)
    · omega

theorem charValue_pad : GlTF.B64.charValue 0x3d < 0 := by decide

theorem foldl_pad (st : GlTF.B64.St) : ∀ (pad : List UInt8),
    (∀ c ∈ pad, c = 0x3d) → pad.foldl GlTF.B64.step st = st
  | [], _ => rfl
  | c :: cs, h => by
    have hc : c = 0x3d := h c (List.mem_cons_self ..)
    simp only [List.foldl]
    rw [show GlTF.B64.step st c = st by subst hc; simp [GlTF.B64.step, charValue_pad]]
    exact foldl_pad st cs (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Trailing `'='` padding does not change the decoded bytes. -/
theorem decode_trimPad (cs : List UInt8) :
    GlTF.B64.decode (GlTF.B64.trimPad cs) = GlTF.B64.decode cs := by
  have key : ∀ t, (∀ c ∈ cs.drop t, c = 0x3d) →
      ((cs.take t).foldl GlTF.B64.step {}).out = (cs.foldl GlTF.B64.step {}).out := by
    intro t h
    conv => rhs; rw [← List.take_append_drop t cs]
    rw [List.foldl_append, foldl_pad _ _ h]
  unfold GlTF.B64.decode GlTF.B64.trimPad
  apply key
  intro c hc
  obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hc
  have hl := trimLenFrom_le cs cs.length
  simp only [List.length_drop] at hi
  have := trimLenFrom_drop cs cs.length (Nat.le_refl _)
    (GlTF.B64.trimLenFrom cs cs.length + i) (by omega) (by omega)
  rw [← hci, List.getElem_drop]
  rw [List.getElem?_eq_getElem (by omega)] at this
  exact Option.some.inj this

/-- Stream invariant: `bits + 8·|out| = 6·(valid chars)`, `bits < 8`. -/
theorem foldl_inv : ∀ (cs : List UInt8) (st : GlTF.B64.St) (k : Nat),
    st.bits < 8 → st.bits + 8 * st.out.length = 6 * k →
    ∃ k', k' ≤ k + cs.length ∧ (cs.foldl GlTF.B64.step st).bits < 8 ∧
      (cs.foldl GlTF.B64.step st).bits + 8 * (cs.foldl GlTF.B64.step st).out.length = 6 * k'
  | [], st, k, hb, hi => ⟨k, by simp, hb, hi⟩
  | c :: cs, st, k, hb, hi => by
    simp only [List.foldl]
    by_cases hv : GlTF.B64.charValue c < 0
    · have : GlTF.B64.step st c = st := by simp [GlTF.B64.step, hv]
      rw [this]
      obtain ⟨k', hk', h1, h2⟩ := foldl_inv cs st k hb hi
      exact ⟨k', by simp; omega, h1, h2⟩
    · by_cases h8 : 8 ≤ st.bits + 6
      · have hb' : (GlTF.B64.step st c).bits = st.bits + 6 - 8 := by
          simp [GlTF.B64.step, hv, h8]
        have ho' : (GlTF.B64.step st c).out.length = st.out.length + 1 := by
          simp [GlTF.B64.step, hv, h8]
        obtain ⟨k', hk', h1, h2⟩ := foldl_inv cs (GlTF.B64.step st c) (k + 1)
          (by omega) (by rw [hb', ho']; omega)
        exact ⟨k', by simp; omega, h1, h2⟩
      · have hb' : (GlTF.B64.step st c).bits = st.bits + 6 := by
          simp [GlTF.B64.step, hv, h8]
        have ho' : (GlTF.B64.step st c).out.length = st.out.length := by
          simp [GlTF.B64.step, hv, h8]
        obtain ⟨k', hk', h1, h2⟩ := foldl_inv cs (GlTF.B64.step st c) (k + 1)
          (by omega) (by rw [hb', ho']; omega)
        exact ⟨k', by simp; omega, h1, h2⟩

/-- The decoder never produces more than `⌊3n/4⌋` bytes. -/
theorem decode_length_le (cs : List UInt8) :
    (GlTF.B64.decode cs).length ≤ cs.length * 3 / 4 := by
  obtain ⟨k', hk', h1, h2⟩ := foldl_inv cs {} 0 (by decide) (by decide)
  unfold GlTF.B64.decode
  simp at hk'
  omega

/-- Hence a buffer of `decodedLen (trimmed length)` bytes holds the whole
    output of decoding the (trimmed) input: `tg3__b64_decode` never truncates. -/
theorem decode_fits (cs : List UInt8) (h : cs.length * 3 < 18446744073709551616) :
    (GlTF.B64.decode (GlTF.B64.trimPad cs)).length ≤
      GlTF.B64.decodedLen (GlTF.B64.trimPad cs).length := by
  have hle : (GlTF.B64.trimPad cs).length ≤ cs.length := by
    simp [GlTF.B64.trimPad]; omega
  unfold GlTF.B64.decodedLen
  rw [Nat.mod_eq_of_lt (by omega)]
  exact decode_length_le _

end GlTF.C.Proofs
