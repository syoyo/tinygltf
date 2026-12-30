/-
  T7 (part): JSON tree construction helpers used by the serializer:
  `tg3json__init_value` callers, value constructors, and raw value copies.
-/
import GlTF.C.Proofs.T4TreeAux
import GlTF.C.Proofs.T7B64

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem copy_value_raw_correct (lc : Locals) (m : Mem) (db od sb os : Nat)
    (dblk sblk : Block)
    (h0 : lc 0 = some (.ptr db od)) (h1 : lc 1 = some (.ptr sb os))
    (hmd : m db = some dblk) (hms : m sb = some sblk)
    (hdo : od + 24 ≤ dblk.length) (hso : os + 24 ≤ sblk.length)
    (hdisj : db ≠ sb ∨ od + 24 ≤ os ∨ os + 24 ≤ od) :
    ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__copy_value_raw.body .normal
      ⟨lc, m.upd db (splice dblk od ((sblk.drop os).take 24)), false⟩ := by
  have hd : EvE Gen.prog ⟨lc, m, false⟩ (.var 0) (.ptr db od) := EvE.var h0
  have hs : EvE Gen.prog ⟨lc, m, false⟩ (.var 1) (.ptr sb os) := EvE.var h1
  have hn : EvE Gen.prog ⟨lc, m, false⟩
      (.const (.int IntTy.u64 24)) (.int IntTy.u64 24) := EvE.const _
  have hbslen : ((sblk.drop os).take 24).length = 24 := by
    simp only [List.length_take, List.length_drop]; omega
  have hmem : memcpyMem m (.ptr db od) (.ptr sb os) 24 =
      .ok (m.upd db (splice dblk od ((sblk.drop os).take 24))) := by
    unfold memcpyMem
    have hnot : ¬ (db = sb ∧ od < os + 24 ∧ os < od + 24) := by
      rintro ⟨heq, h1, h2⟩
      rcases hdisj with hne | hle | hle
      · exact hne heq
      · omega
      · omega
    simp only [hnot, if_false]
    have hread : readBytes m sb os 24 = .ok ((sblk.drop os).take 24) := by
      simp [readBytes, hms, hso]
    rw [hread]
    exact writeBytes_eq m db od dblk hmd _ (by rw [hbslen]; exact hdo)
  have hx := ExS.memcpy hd hs hn rfl hmem
  rw [show Gen.tg3json__copy_value_raw.body =
    .memcpy (.var 0) (.var 1) (.const (.int IntTy.u64 24)) from rfl]
  exact hx

theorem splice_replicate_zero (bytes : Block) (len : Nat)
    (h : bytes.length = len) :
    splice (List.replicate (len + 1) 0) 0 bytes = bytes ++ [0] := by
  unfold splice
  rw [List.take_zero, List.nil_append, h, show 0 + len = len by omega,
    List.drop_replicate, show len + 1 - len = 1 by omega]
  rfl

theorem evStrndupSize (lc : Locals) (m : Mem) (ro : Bool) (len : Nat)
    (h1 : lc 1 = some (.int IntTy.u64 len))
    (hlen : len + 1 < 18446744073709551616) :
    EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .add (some IntTy.u64) (.var 1)
        (.cast IntTy.u64 (.const (.int IntTy.i32 1))))
      (.int IntTy.u64 (len + 1)) := by
  have hlen64 : len < 18446744073709551616 := by omega
  have hc : EvE Gen.prog ⟨lc, m, ro⟩
      (.cast IntTy.u64 (.const (.int IntTy.i32 1))) (.int IntTy.u64 1) :=
    EvE.cast (EvE.const _) (evalCast_u64_u32_lt 1 (by decide))
  exact EvE.bin (EvE.var h1) hc (evalBinAddU64NZ len 1 hlen64 (by decide) hlen)

/-- Allocating `len + 1` bytes through `tg3json__strndup_local` fails cleanly. -/
theorem strndup_local_fail (lc : Locals) (m m1 : Mem) (len : Nat)
    (h1 : lc 1 = some (.int IntTy.u64 len))
    (hlen : len + 1 < 18446744073709551616)
    (halloc : allocStep m (len + 1) = .ok (none, m1)) :
    ∃ lc', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__strndup_local.body
        (.ret (some .null)) ⟨lc', m1, false⟩ ∧
      lc' = lc.upd 2 .null ∧ m1 = m := by
  have hsize := evStrndupSize lc m false len h1 hlen
  let locA := lc.upd 2 .null
  have hallocEx : ExS Gen.prog ⟨lc, m, false⟩
      (.alloc (some 2) (.bin .add (some IntTy.u64) (.var 1)
        (.cast IntTy.u64 (.const (.int IntTy.i32 1))))) .normal
      ⟨locA, m1, false⟩ := by
    have h := exs_alloc_dst (lc := lc) (m := m) (d := 2)
      (sizeE := (.bin .add (some IntTy.u64) (.var 1)
        (.cast IntTy.u64 (.const (.int IntTy.i32 1)))))
      (t := IntTy.u64) (n := len + 1) (oid := none) (m1 := m1) hsize halloc
    simpa [locA] using h
  have h2 : locA 2 = some .null := by simp [locA, Locals.upd]
  have hnot : EvE Gen.prog ⟨locA, m1, false⟩
      (.un .lnot IntTy.i32 (.var 2)) (boolVal true) :=
    evLnotNull (EvE.var h2)
  have hret : ExS Gen.prog ⟨locA, m1, false⟩ (.ret (some (.const .null)))
      (.ret (some .null)) ⟨locA, m1, false⟩ := ExS.ret (EvE.const _)
  have hite : ExS Gen.prog ⟨locA, m1, false⟩
      (.ite (.un .lnot IntTy.i32 (.var 2)) (.ret (some (.const .null))) .skip)
      (.ret (some .null)) ⟨locA, m1, false⟩ :=
    ExS.ite (bc := true) hnot (truthy_boolVal true) hret
  have hbody : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__strndup_local.body
      (.ret (some .null)) ⟨locA, m1, false⟩ := by
    rw [show Gen.tg3json__strndup_local.body =
      .seq (.alloc (some 2) (.bin .add (some IntTy.u64) (.var 1)
          (.cast IntTy.u64 (.const (.int IntTy.i32 1)))))
        (.seq (.ite (.un .lnot IntTy.i32 (.var 2)) (.ret (some (.const .null))) .skip)
          (.seq (.ite (.bin .gt (some IntTy.u64) (.var 1)
              (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
            (.memcpy (.var 2) (.var 0) (.var 1)) .skip)
            (.seq (.store (.int IntTy.i8) (.index (.var 2) (.var 1) 1)
                (.cast IntTy.i8 (.const (.int IntTy.i32 0))))
              (.ret (some (.var 2)))))) from rfl]
    exact ExS.seq hallocEx (ExS.seq_ret hite)
  exact ⟨locA, hbody, rfl, GlTF.C.Alloc.allocStep_failure halloc⟩

/-- Successful `tg3json__strndup_local`: allocates `len + 1` zeroed bytes,
    copies the source bytes, terminates the copy with NUL, and returns the new
    block. -/
theorem strndup_local_success
    (lc : Locals) (m m1 : Mem) (sb so len nb : Nat) (sblk : Block)
    (h0 : lc 0 = some (.ptr sb so))
    (h1 : lc 1 = some (.int IntTy.u64 len))
    (hm : m sb = some sblk) (hso : so + len ≤ sblk.length)
    (hlen : len + 1 < 18446744073709551616)
    (hmeta : sb ≠ allocMetaBlockId)
    (halloc : allocStep m (len + 1) = .ok (some nb, m1)) :
    let bytes := (sblk.drop so).take len
    let mOut := m1.upd nb (bytes ++ [0])
    ∃ lc', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__strndup_local.body
        (.ret (some (.ptr nb 0))) ⟨lc', mOut, false⟩ ∧
      lc' = lc.upd 2 (.ptr nb 0) ∧
      mOut nb = some (bytes ++ [0]) ∧
      m nb = none ∧ m1 nb = some (List.replicate (len + 1) 0) ∧
      bytes.length = len ∧
      (∀ x, x ≠ nb → x ≠ allocMetaBlockId → mOut x = m x) := by
  intro bytes mOut
  have hsize := evStrndupSize lc m false len h1 hlen
  let locA := lc.upd 2 (.ptr nb 0)
  have hallocEx : ExS Gen.prog ⟨lc, m, false⟩
      (.alloc (some 2) (.bin .add (some IntTy.u64) (.var 1)
        (.cast IntTy.u64 (.const (.int IntTy.i32 1))))) .normal
      ⟨locA, m1, false⟩ := by
    have h := exs_alloc_dst (lc := lc) (m := m) (d := 2)
      (sizeE := (.bin .add (some IntTy.u64) (.var 1)
        (.cast IntTy.u64 (.const (.int IntTy.i32 1)))))
      (t := IntTy.u64) (n := len + 1) (oid := some nb) (m1 := m1) hsize halloc
    simpa [locA] using h
  obtain ⟨hfresh, _hnb_lt, hm1_nb_rep⟩ := allocStep_success_block halloc
  have hm1_nb : m1 nb = some (List.replicate (len + 1) 0) := by
    simpa using hm1_nb_rep
  have hsb_ne_nb : sb ≠ nb := by
    intro heq
    rw [heq, hfresh] at hm
    simp at hm
  have hm1_sb : m1 sb = some sblk := by
    rw [GlTF.C.Alloc.allocStep_success_other halloc hmeta hsb_ne_nb]
    exact hm
  have hbytes_len : bytes.length = len := by
    simp only [bytes, List.length_take, List.length_drop]
    omega
  have hl2 : locA 2 = some (.ptr nb 0) := by simp [locA, Locals.upd]
  have h1A : locA 1 = some (.int IntTy.u64 len) := by simp [locA, Locals.upd, h1]
  have hnot : EvE Gen.prog ⟨locA, m1, false⟩
      (.un .lnot IntTy.i32 (.var 2)) (boolVal false) :=
    evLnotPtr (EvE.var hl2)
  have hite1 : ExS Gen.prog ⟨locA, m1, false⟩
      (.ite (.un .lnot IntTy.i32 (.var 2)) (.ret (some (.const .null))) .skip)
      .normal ⟨locA, m1, false⟩ :=
    ExS.ite (bc := false) hnot (truthy_boolVal false) ExS.skip
  have hgtEv : EvE Gen.prog ⟨locA, m1, false⟩
      (.bin .gt (some IntTy.u64) (.var 1)
        (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
      (boolVal (len > 0)) := by
    have hc0 : EvE Gen.prog ⟨locA, m1, false⟩
        (.cast IntTy.u64 (.const (.int IntTy.i32 0))) (.int IntTy.u64 0) :=
      EvE.cast (EvE.const _) evalCast_u64_i32_zero
    exact EvE.bin (EvE.var h1A) hc0 (evalBin_gt_u64 len 0 (by omega) (by decide))
  have hmOut_eq_m1_of_zero : len = 0 → mOut = m1 := by
    intro hlen0
    have hbytes0 : bytes = [] := by
      simp [bytes, hlen0]
    have hblk : bytes ++ [0] = List.replicate (len + 1) 0 := by
      simp [hbytes0, hlen0]
    dsimp [mOut]
    rw [hblk]
    exact Mem.upd_same_val m1 nb _ hm1_nb
  have hite2 : ExS Gen.prog ⟨locA, m1, false⟩
      (.ite (.bin .gt (some IntTy.u64) (.var 1)
          (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
        (.memcpy (.var 2) (.var 0) (.var 1)) .skip)
      .normal ⟨locA, mOut, false⟩ := by
    by_cases hpos : len > 0
    · have hgtT : EvE Gen.prog ⟨locA, m1, false⟩
          (.bin .gt (some IntTy.u64) (.var 1)
            (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal true) := by
        simpa [hpos] using hgtEv
      have hmem : memcpyMem m1 (.ptr nb 0) (.ptr sb so) len =
          .ok (m1.upd nb (splice (List.replicate (len + 1) 0) 0 bytes)) := by
        unfold memcpyMem
        have hne : nb ≠ sb := Ne.symm hsb_ne_nb
        have hnotov : ¬ (nb = sb ∧ 0 < so + len ∧ so < 0 + len) := by
          rintro ⟨heq, _⟩; exact hne heq
        simp only [hnotov, if_false]
        have hread : readBytes m1 sb so len = .ok bytes := by
          simp [readBytes, hm1_sb, hso, bytes]
        rw [hread]
        exact writeBytes_eq m1 nb 0 (List.replicate (len + 1) 0) hm1_nb
          bytes (by rw [List.length_replicate]; omega)
      have hsp : splice (List.replicate (len + 1) 0) 0 bytes = bytes ++ [0] :=
        splice_replicate_zero bytes len hbytes_len
      have hmem' : memcpyMem m1 (.ptr nb 0) (.ptr sb so) len =
          .ok (m1.upd nb (bytes ++ [0])) := by
        simpa [hsp] using hmem
      have h0A : locA 0 = some (.ptr sb so) := by
        simp [locA, Locals.upd, h0]
      have hmc := ExS.memcpy (p := Gen.prog) (s := ⟨locA, m1, false⟩)
        (EvE.var (p := Gen.prog) (s := ⟨locA, m1, false⟩)
          (i := 2) (v := .ptr nb 0) hl2)
        (EvE.var (p := Gen.prog) (s := ⟨locA, m1, false⟩)
          (i := 0) (v := .ptr sb so) h0A)
        (EvE.var (p := Gen.prog) (s := ⟨locA, m1, false⟩)
          (i := 1) (v := .int IntTy.u64 len) h1A) rfl hmem'
      have hmc' : ExS Gen.prog ⟨locA, m1, false⟩
          (.memcpy (.var 2) (.var 0) (.var 1)) .normal
          ⟨locA, mOut, false⟩ := by simpa [mOut] using hmc
      exact ExS.ite (bc := true) hgtT (truthy_boolVal true) hmc'
    · have hgtF : EvE Gen.prog ⟨locA, m1, false⟩
          (.bin .gt (some IntTy.u64) (.var 1)
            (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal false) := by
        have hnf : (len > 0) = False := by simpa using hpos
        simpa [hnf] using hgtEv
      have hskip : ExS Gen.prog ⟨locA, m1, false⟩ .skip .normal
          ⟨locA, mOut, false⟩ := by
        have hlen0 : len = 0 := by omega
        have heq := hmOut_eq_m1_of_zero hlen0
        rw [heq]
        exact ExS.skip
      exact ExS.ite (bc := false) hgtF (truthy_boolVal false) hskip
  have hmOut_nb : mOut nb = some (bytes ++ [0]) := by simp [mOut, Mem.upd]
  have hmOut_len : (bytes ++ [0]).length = len + 1 := by simp [hbytes_len]
  have haddr : EvE Gen.prog ⟨locA, mOut, false⟩
      (.index (.var 2) (.var 1) 1) (.ptr nb len) := by
    refine EvE.index (EvE.var hl2) (EvE.var h1A) ?_
    simp only [IntTy.u64, Bool.false_eq_true, ite_false, Nat.mul_one, Nat.zero_add]
    simp [ptrAddN, hmOut_nb, hmOut_len]
  have hval : EvE Gen.prog ⟨locA, mOut, false⟩
      (.cast IntTy.i8 (.const (.int IntTy.i32 0))) (.int IntTy.i8 0) :=
    EvE.cast (EvE.const _) evalCast_i8_i32_zero
  have hstore_splice : splice (bytes ++ [0]) len [0] = bytes ++ [0] := by
    rw [← hbytes_len]
    exact splice_append_zero bytes
  have hstore_eq : C.store mOut (.int IntTy.i8) (.ptr nb len) (.int IntTy.i8 0)
      = .ok mOut := by
    have hsi := store_i8_byte mOut nb len (bytes ++ [0]) hmOut_nb 0 (by omega) (by decide)
    have hzero : (0 : Nat).toUInt8 = (0 : UInt8) := by decide
    rw [hzero] at hsi
    rw [hsi, hstore_splice, Mem.upd_same_val mOut nb (bytes ++ [0]) hmOut_nb]
  have hstore : ExS Gen.prog ⟨locA, mOut, false⟩
      (.store (.int IntTy.i8) (.index (.var 2) (.var 1) 1)
        (.cast IntTy.i8 (.const (.int IntTy.i32 0)))) .normal
      ⟨locA, mOut, false⟩ :=
    ExS.store haddr hval rfl hstore_eq
  have hret : ExS Gen.prog ⟨locA, mOut, false⟩ (.ret (some (.var 2)))
      (.ret (some (.ptr nb 0))) ⟨locA, mOut, false⟩ :=
    ExS.ret (EvE.var hl2)
  have hbody : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__strndup_local.body
      (.ret (some (.ptr nb 0))) ⟨locA, mOut, false⟩ := by
    rw [show Gen.tg3json__strndup_local.body =
      .seq (.alloc (some 2) (.bin .add (some IntTy.u64) (.var 1)
          (.cast IntTy.u64 (.const (.int IntTy.i32 1)))))
        (.seq (.ite (.un .lnot IntTy.i32 (.var 2)) (.ret (some (.const .null))) .skip)
          (.seq (.ite (.bin .gt (some IntTy.u64) (.var 1)
              (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
            (.memcpy (.var 2) (.var 0) (.var 1)) .skip)
            (.seq (.store (.int IntTy.i8) (.index (.var 2) (.var 1) 1)
                (.cast IntTy.i8 (.const (.int IntTy.i32 0))))
              (.ret (some (.var 2)))))) from rfl]
    exact ExS.seq hallocEx (ExS.seq hite1 (ExS.seq hite2 (ExS.seq hstore hret)))
  have hmOut_other : ∀ x, x ≠ nb → x ≠ allocMetaBlockId → mOut x = m x := by
    intro x hxb hxm
    simp only [mOut, Mem.upd, if_neg hxb]
    exact GlTF.C.Alloc.allocStep_success_other halloc hxm hxb
  exact ⟨locA, hbody, rfl, hmOut_nb, hfresh, hm1_nb, hbytes_len, hmOut_other⟩

/-! ### `tg3json__reserve_bytes` -/

theorem evNegOneU64 (s : State) :
    EvE Gen.prog s
      (.cast IntTy.u64 (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
      (.int IntTy.u64 18446744073709551615) := by
  have hneg : EvE Gen.prog s
      (.un .neg IntTy.i32 (.const (.int IntTy.i32 1)))
      (.int IntTy.i32 4294967295) :=
    EvE.un (EvE.const _) evalUn_neg_i32_one
  exact EvE.cast hneg (by
    simp [evalCast, IntTy.u64, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus])

theorem evalBin_ne_u64 (a c : Nat) (ha : a < 18446744073709551616)
    (hc : c < 18446744073709551616) :
    evalBin .ne (some IntTy.u64) (.int IntTy.u64 a) (.int IntTy.u64 c)
      = .ok (boolVal (a ≠ c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u64, IntTy.modulus,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc, boolVal]

theorem evReserveLimit (lc : Locals) (m : Mem) (ro : Bool) (es : Nat)
    (h1 : lc 1 = some (.int IntTy.u64 es))
    (hes : es < 18446744073709551616) (hes0 : es ≠ 0) :
    EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .div (some IntTy.u64)
        (.cast IntTy.u64 (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
        (.var 1))
      (.int IntTy.u64 (18446744073709551615 / es)) := by
  have hneg := evNegOneU64 (s := ⟨lc, m, ro⟩)
  exact EvE.bin hneg (EvE.var h1)
    (evalBin_div_u64 18446744073709551615 es (by omega) hes hes0)

def reserveOldIds (oldptr : Val) : List Nat :=
  match oldptr with
  | .ptr ob 0 => [ob]
  | _ => []

def ReservePost (m m' : Mem) (pp po : Nat) (oldptr : Val)
    (old_bytes new_bytes : Nat) (res : Val) : Prop :=
  (res = .int IntTy.i32 0 ∧ m' = m) ∨
  ∃ nb newblk,
    res = .int IntTy.i32 1 ∧
    m nb = none ∧ nb < stackBlockBase ∧ nb ≠ allocMetaBlockId ∧
    m' nb = some newblk ∧ newblk.length = new_bytes ∧
    (oldptr = .null → newblk = List.replicate new_bytes 0) ∧
    (∀ ob oblk, oldptr = .ptr ob 0 → m ob = some oblk → old_bytes ≤ oblk.length →
      m' ob = none ∧
      newblk = List.take old_bytes oblk ++ List.replicate (new_bytes - old_bytes) 0) ∧
    (∃ pblk, m pp = some pblk ∧ po + 8 ≤ pblk.length ∧
      m' pp = some (splice pblk po (encodeLE 8 (ptrPack (.ptr nb 0))))) ∧
    (∀ x, x ≠ pp → x ≠ nb → x ∉ reserveOldIds oldptr → x ≠ allocMetaBlockId →
      m' x = m x)

def rbLe : Expr :=
  .bin .le (some IntTy.u64) (.var 2) (.var 3)
def rbCall : Stmt := .call (some 8) 104 [(.var 3), (.var 2)]
def rbCheck : Expr :=
  .land (.bin .ne (some IntTy.u64) (.var 1)
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
    (.bin .gt (some IntTy.u64) (.var 8)
      (.bin .div (some IntTy.u64)
        (.cast IntTy.u64 (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
        (.var 1)))
def rbRet0 : Stmt := .ret (some (.const (.int IntTy.i32 0)))
def rbRet1 : Stmt := .ret (some (.const (.int IntTy.i32 1)))
def rbLoadOld : Stmt := .set 4 (.load .ptr (.var 0))
def rbSetOld : Stmt := .set 6 (.bin .mul (some IntTy.u64) (.var 1) (.var 3))
def rbSetNew : Stmt := .set 7 (.bin .mul (some IntTy.u64) (.var 1) (.var 8))
def rbAlloc : Stmt := .alloc (some 5) (.var 7)
def rbNull : Stmt :=
  .ite (.un .lnot IntTy.i32 (.var 5)) rbRet0 .skip
def rbCopy : Stmt :=
  .ite (.land (.var 4)
      (.bin .gt (some IntTy.u64) (.var 6)
        (.cast IntTy.u64 (.const (.int IntTy.i32 0)))))
    (.memcpy (.var 5) (.var 4) (.var 6)) .skip
def rbFree : Stmt := .ite (.var 4) (.freeAny (.var 4)) .skip
def rbStore : Stmt := .store .ptr (.var 0) (.var 5)
def rbRet : Stmt := rbRet1

theorem reserve_bytes_body_eq : Gen.tg3json__reserve_bytes.body =
    .seq (.ite rbLe rbRet1 .skip)
      (.seq rbCall (.seq (.ite rbCheck rbRet0 .skip)
        (.seq rbLoadOld (.seq rbSetOld (.seq rbSetNew
          (.seq rbAlloc (.seq rbNull (.seq rbCopy (.seq rbFree (.seq rbStore rbRet)))))))))) := rfl

theorem evVarAt {lc : Locals} {m : Mem} {ro : Bool} {i : Nat} {v : Val}
    (h : lc i = some v) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.var i) v := EvE.var h

theorem reserve_bytes_no_grow_correct
    (lc : Locals) (m : Mem) (es needed cap : Nat)
    (h1 : lc 1 = some (.int IntTy.u64 es))
    (h2 : lc 2 = some (.int IntTy.u64 needed))
    (h3 : lc 3 = some (.int IntTy.u64 cap))
    (hes : es < 18446744073709551616)
    (hneeded : needed < 18446744073709551616)
    (hcap : cap < 18446744073709551616)
    (hle : needed ≤ cap) :
    ∃ lc', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__reserve_bytes.body
        (.ret (some (.int IntTy.i32 1))) ⟨lc', m, false⟩ := by
  have hleEv : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .le (some IntTy.u64) (.var 2) (.var 3)) (boolVal true) := by
    have h := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) h2)
      (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) h3)
      (evalBin_le_u64 needed cap hneeded hcap)
    simpa [hle] using h
  have hret : ExS Gen.prog ⟨lc, m, false⟩ (.ret (some (.const (.int IntTy.i32 1))))
      (.ret (some (.int IntTy.i32 1))) ⟨lc, m, false⟩ := ExS.ret (EvE.const _)
  have hite : ExS Gen.prog ⟨lc, m, false⟩
      (.ite (.bin .le (some IntTy.u64) (.var 2) (.var 3))
        (.ret (some (.const (.int IntTy.i32 1)))) .skip)
      (.ret (some (.int IntTy.i32 1))) ⟨lc, m, false⟩ :=
    ExS.ite (bc := true) hleEv (truthy_boolVal true) hret
  rw [reserve_bytes_body_eq]
  exact ⟨lc, ExS.seq_ret (a := .ite rbLe rbRet1 .skip)
    (b := .seq rbCall (.seq (.ite rbCheck rbRet0 .skip)
      (.seq rbLoadOld (.seq rbSetOld (.seq rbSetNew
        (.seq rbAlloc (.seq rbNull (.seq rbCopy (.seq rbFree (.seq rbStore rbRet)))))))))) hite⟩

theorem splice_replicate_tail (bytes : Block) (n k : Nat)
    (h : bytes.length = k) (hk : k ≤ n) :
    splice (List.replicate n 0) 0 bytes = bytes ++ List.replicate (n - k) 0 := by
  unfold splice
  rw [List.take_zero, List.nil_append, h, show 0 + k = k by omega,
    List.drop_replicate, show n - k = n - k by rfl]

theorem reserve_bytes_tail_correct
    (lc : Locals) (m : Mem) (pp po es needed cap nc : Nat) (pblk : Block)
    (oldptr : Val)
    (h0 : lc 0 = some (.ptr pp po))
    (h1 : lc 1 = some (.int IntTy.u64 es))
    (h3 : lc 3 = some (.int IntTy.u64 cap))
    (h8 : lc 8 = some (.int IntTy.u64 nc))
    (hm : m pp = some pblk)
    (hpo : po + 8 ≤ pblk.length)
    (hptr : Fld pblk po (ptrPack oldptr))
    (hes : es < 18446744073709551616)
    (hcap : cap < 18446744073709551616)
    (holdmul : es * cap < 18446744073709551616)
    (hold : oldptr = .null ∨ ∃ ob oblk, oldptr = .ptr ob 0 ∧ ob < 4294967295 ∧
      m ob = some oblk ∧ es * cap ≤ oblk.length ∧ pp ≠ ob ∧ ob ≠ allocMetaBlockId)
    (hppmeta : pp ≠ allocMetaBlockId)
    (hcaple : cap ≤ needed)
    (hnc : needed ≤ nc)
    (hnc2 : nc < 18446744073709551616)
    (hnewlt : es * nc < 18446744073709551616) :
    ∃ lc' res m',
      ExS Gen.prog ⟨lc, m, false⟩
        (.seq rbLoadOld (.seq rbSetOld (.seq rbSetNew
          (.seq rbAlloc (.seq rbNull (.seq rbCopy (.seq rbFree (.seq rbStore rbRet))))))))
        (.ret (some res)) ⟨lc', m', false⟩ ∧
      lc' 8 = some (.int IntTy.u64 nc) ∧
      ReservePost m m' pp po oldptr (es * cap) (es * nc) res := by
  let l4 := lc.upd 4 oldptr
  have h4 : l4 4 = some oldptr := by simp [l4, Locals.upd]
  have hloadOld : ExS Gen.prog ⟨lc, m, false⟩ rbLoadOld .normal ⟨l4, m, false⟩ := by
    rcases hold with hnull | ⟨ob, oblk, hptrval, hob, hm_ob, -, -, -⟩
    · subst hnull
      have hload := evLoadNullAt (rr := false)
        (e := (.var 0)) (b := pp) (o := po) (blk := pblk)
        (evVarAt (ro := false) h0) hm hptr
      exact ExS.set hload
    · subst hptrval
      have hload := evLoadPtrK (rr := false)
        (e := (.var 0)) (b := pp) (o := po) (blk := pblk)
        (pb := ob) (k := 0)
        (evVarAt (ro := false) h0) hm hptr hob (by decide)
      exact ExS.set hload
  have h1'' : l4 1 = some (.int IntTy.u64 es) := by simp [l4, Locals.upd, h1]
  have h3'' : l4 3 = some (.int IntTy.u64 cap) := by simp [l4, Locals.upd, h3]
  have h8' : l4 8 = some (.int IntTy.u64 nc) := by simp [l4, Locals.upd, h8]
  -- old_bytes
  let l6 := l4.upd 6 (.int IntTy.u64 (es * cap))
  have hsetOld : ExS Gen.prog ⟨l4, m, false⟩ rbSetOld .normal ⟨l6, m, false⟩ := by
    have hmul := EvE.bin (p := Gen.prog) (s := ⟨l4, m, false⟩)
      (evVarAt h1'') (evVarAt h3'') (evalBin_mul_u64 es cap hes hcap)
    have hmul' : EvE Gen.prog ⟨l4, m, false⟩
        (.bin .mul (some IntTy.u64) (.var 1) (.var 3))
        (.int IntTy.u64 (es * cap)) := by
      simpa [Nat.mod_eq_of_lt holdmul] using hmul
    exact ExS.set hmul'
  have h6 : l6 6 = some (.int IntTy.u64 (es * cap)) := by simp [l6, Locals.upd]
  -- new_bytes (slots 1 and 8 are unchanged by the write to slot 6)
  have h1l6 : l6 1 = some (.int IntTy.u64 es) := by simp [l6, l4, Locals.upd, h1]
  have h8l6 : l6 8 = some (.int IntTy.u64 nc) := by simp [l6, l4, Locals.upd, h8]
  let l7 := l6.upd 7 (.int IntTy.u64 (es * nc))
  have hsetNew : ExS Gen.prog ⟨l6, m, false⟩ rbSetNew .normal ⟨l7, m, false⟩ := by
    have hmul := EvE.bin (p := Gen.prog) (s := ⟨l6, m, false⟩)
      (evVarAt h1l6) (evVarAt h8l6) (evalBin_mul_u64 es nc hes hnc2)
    have hmul' : EvE Gen.prog ⟨l6, m, false⟩
        (.bin .mul (some IntTy.u64) (.var 1) (.var 8))
        (.int IntTy.u64 (es * nc)) := by
      simpa [Nat.mod_eq_of_lt hnewlt] using hmul
    exact ExS.set hmul'
  have h7 : l7 7 = some (.int IntTy.u64 (es * nc)) := by simp [l7, Locals.upd]
  obtain ⟨p, hal⟩ : ∃ p, allocStep m (es * nc) = .ok p := by
    unfold allocStep
    cases hm : readAllocMeta m with
    | none => exact ⟨(none, m), by simp [hm]⟩
    | some q =>
      simp only [hm]
      by_cases hcond : es * nc > q.2 ∨ 4294967296 ≤ q.1 ∨
          q.1 = allocMetaBlockId ∨ stackBlockBase ≤ q.1 ∨ (m q.1).isSome = true
      · exact ⟨(none, m), by rw [if_pos hcond]⟩
      · exact ⟨_, by rw [if_neg hcond]⟩
  obtain ⟨oid, m1⟩ := p
  cases oid with
    | none =>
      have hallocEx : ExS Gen.prog ⟨l7, m, false⟩ rbAlloc .normal
          ⟨l7.upd 5 .null, m1, false⟩ := by
        have h := exs_alloc_dst (lc := l7) (m := m) (d := 5) (sizeE := (.var 7))
          (t := IntTy.u64) (n := es * nc) (oid := none) (m1 := m1) (evVarAt h7) hal
        simpa [rbAlloc] using h
      have hm1 : m1 = m := GlTF.C.Alloc.allocStep_failure hal
      have h5 : (l7.upd 5 .null) 5 = some .null := by simp [Locals.upd]
      have hnot : EvE Gen.prog ⟨l7.upd 5 .null, m1, false⟩
          (.un .lnot IntTy.i32 (.var 5)) (boolVal true) :=
        evLnotNull (EvE.var h5)
      have hnull : ExS Gen.prog ⟨l7.upd 5 .null, m1, false⟩ rbNull
          (.ret (some (.int IntTy.i32 0))) ⟨l7.upd 5 .null, m1, false⟩ :=
        ExS.ite (bc := true) hnot (truthy_boolVal true) (ExS.ret (EvE.const _))
      have hlc8 : (l7.upd 5 .null) 8 = some (.int IntTy.u64 nc) := by
        simp [l7, l6, l4, Locals.upd, h8]
      refine ⟨l7.upd 5 .null, .int IntTy.i32 0, m1, ?_, hlc8,
        Or.inl ⟨rfl, by rw [hm1]⟩⟩
      exact ExS.seq hloadOld (ExS.seq hsetOld (ExS.seq hsetNew
        (ExS.seq hallocEx (ExS.seq_ret hnull))))
    | some nb =>
      have hallocEx : ExS Gen.prog ⟨l7, m, false⟩ rbAlloc .normal
          ⟨l7.upd 5 (.ptr nb 0), m1, false⟩ := by
        have h := exs_alloc_dst (lc := l7) (m := m) (d := 5) (sizeE := (.var 7))
          (t := IntTy.u64) (n := es * nc) (oid := some nb) (m1 := m1) (evVarAt h7) hal
        simpa [rbAlloc] using h
      obtain ⟨hfresh, hnb_lt, hm1_nb_rep⟩ := allocStep_success_block hal
      have hm1_nb : m1 nb = some (List.replicate (es * nc) 0) := by
        simpa using hm1_nb_rep
      have hpp_ne_nb : pp ≠ nb := by
        intro heq
        rw [heq, hfresh] at hm
        simp at hm
      have hnb_ne_pp : nb ≠ pp := Ne.symm hpp_ne_nb
      have hm1_pp : m1 pp = some pblk := by
        rw [GlTF.C.Alloc.allocStep_success_other hal (b := pp) hppmeta hpp_ne_nb]
        exact hm
      let l5 := l7.upd 5 (.ptr nb 0)
      have h5 : l5 5 = some (.ptr nb 0) := by simp [l5, Locals.upd]
      have h4' : l5 4 = some oldptr := by
        simp [l5, l7, l6, l4, Locals.upd]
      have h6' : l5 6 = some (.int IntTy.u64 (es * cap)) := by
        simp [l5, l7, l6, l4, Locals.upd]
      have h7' : l5 7 = some (.int IntTy.u64 (es * nc)) := by
        simp [l5, l7, l6, l4, Locals.upd]
      have h0' : l5 0 = some (.ptr pp po) := by
        simp [l5, l7, l6, l4, Locals.upd, h0]
      have hnot : EvE Gen.prog ⟨l5, m1, false⟩
          (.un .lnot IntTy.i32 (.var 5)) (boolVal false) :=
        evLnotPtr (evVarAt h5)
      have hnull : ExS Gen.prog ⟨l5, m1, false⟩ rbNull .normal ⟨l5, m1, false⟩ :=
        ExS.ite (bc := false) hnot (truthy_boolVal false) ExS.skip
      rcases hold with hnullold | ⟨ob, oblk, hptrval, hob, hm_ob, hlen_ge, hpp_ne_ob, hob_meta⟩
      · -- old pointer is null: no copy, no free
        have hcopy : ExS Gen.prog ⟨l5, m1, false⟩ rbCopy .normal ⟨l5, m1, false⟩ := by
          have hv : EvE Gen.prog ⟨l5, m1, false⟩ (.var 4) .null := by
            rw [hnullold] at h4'; exact evVarAt h4'
          have hcond : EvE Gen.prog ⟨l5, m1, false⟩
              (.land (.var 4)
                (.bin .gt (some IntTy.u64) (.var 6)
                  (.cast IntTy.u64 (.const (.int IntTy.i32 0))))) (boolVal false) := by
            exact EvE.land_false hv (by simp [truthy])
          exact ExS.ite (bc := false) hcond (truthy_boolVal false) ExS.skip
        have hfree : ExS Gen.prog ⟨l5, m1, false⟩ rbFree .normal ⟨l5, m1, false⟩ := by
          have hv : EvE Gen.prog ⟨l5, m1, false⟩ (.var 4) .null := by
            rw [hnullold] at h4'; exact evVarAt h4'
          exact ExS.ite (bc := false) hv rfl ExS.skip
        have hstore := exsStorePtrAt (lc := l5) (m := m1) (ro := false)
          (addrE := (.var 0)) (valE := (.var 5))
          (evVarAt h0') (evVarAt h5) rfl hm1_pp hpo
        have hstore' : ExS Gen.prog ⟨l5, m1, false⟩ rbStore .normal
            ⟨l5, m1.upd pp (splice pblk po (encodeLE 8 (ptrPack (.ptr nb 0)))), false⟩ := by
          simpa [rbStore] using hstore
        have hlc8 : l5 8 = some (.int IntTy.u64 nc) := by
          simp [l5, l7, l6, l4, Locals.upd, h8]
        refine ⟨l5, .int IntTy.i32 1, m1.upd pp (splice pblk po
            (encodeLE 8 (ptrPack (.ptr nb 0)))), ?_, hlc8, Or.inr ⟨nb,
          List.replicate (es * nc) 0, rfl, hfresh, (GlTF.C.Alloc.allocStep_success hal).2.1,
          by simp [allocMetaBlockId]; omega,
          by simp [Mem.upd, hnb_ne_pp, hm1_nb],
          by simp,
          fun _ => rfl,
          fun ob' oblk' heq => by rw [hnullold] at heq; simp at heq,
          ⟨pblk, hm, hpo, by simp [Mem.upd]⟩, ?_⟩⟩
        exact ExS.seq hloadOld (ExS.seq hsetOld (ExS.seq hsetNew
          (ExS.seq hallocEx (ExS.seq hnull (ExS.seq hcopy (ExS.seq hfree
            (ExS.seq hstore' (ExS.ret (EvE.const _)))))))))
        · intro x hxpp hxnb hxob hxm
          simp only [Mem.upd, if_neg hxpp]
          have h1 := GlTF.C.Alloc.allocStep_success_other hal hxm hxnb
          simp [h1]
      · -- old pointer is a live block
        subst hptrval
        have hob_ne_nb : ob ≠ nb := by
          intro heq
          rw [heq, hfresh] at hm_ob
          simp at hm_ob
        have hnb_ne_ob : nb ≠ ob := Ne.symm hob_ne_nb
        have hm1_ob : m1 ob = some oblk := by
          rw [GlTF.C.Alloc.allocStep_success_other hal hob_meta hob_ne_nb]
          exact hm_ob
        have hbytes_len : (oblk.take (es * cap)).length = es * cap := by
          rw [List.length_take]; omega
        have holdb_le : es * cap ≤ es * nc := by
          by_cases he0 : es = 0
          · subst he0; simp
          · exact Nat.mul_le_mul_left es (Nat.le_trans hcaple hnc)
        have hcopy : ExS Gen.prog ⟨l5, m1, false⟩ rbCopy .normal
            ⟨l5, m1.upd nb (oblk.take (es * cap)
              ++ List.replicate (es * nc - es * cap) 0), false⟩ := by
          by_cases hold0 : es * cap = 0
          · have hz : es * cap = 0 := hold0
            rw [hz] at h6'
            have hv : EvE Gen.prog ⟨l5, m1, false⟩ (.var 4) (.ptr ob 0) :=
              evVarAt h4'
            have hgt := EvE.bin (evVarAt h6') (evConstCastU64Zero (s := ⟨l5, m1, false⟩))
              (evalBin_gt_u64 0 0 (by omega) (by decide))
            have hcond : EvE Gen.prog ⟨l5, m1, false⟩
                (.land (.var 4)
                  (.bin .gt (some IntTy.u64) (.var 6)
                    (.cast IntTy.u64 (.const (.int IntTy.i32 0))))) (boolVal false) :=
              EvE.land_true hv (by simp [truthy]) hgt (truthy_boolVal false)
            refine ExS.ite (bc := false) hcond (truthy_boolVal false) ?_
            rw [hz,
              show (oblk.take 0 ++ List.replicate (es * nc - 0) 0) =
                List.replicate (es * nc) 0 from by simp,
              Mem.upd_same_val m1 nb (List.replicate (es * nc) 0) hm1_nb]
            exact ExS.skip
          · have hmem : memcpyMem m1 (.ptr nb 0) (.ptr ob 0) (es * cap) =
                .ok (m1.upd nb (splice (List.replicate (es * nc) 0) 0
                  (oblk.take (es * cap)))) := by
              unfold memcpyMem
              have hnotov : ¬ (nb = ob ∧ 0 < 0 + es * cap ∧ 0 < 0 + es * cap) := by
                rintro ⟨heq, _⟩; exact hnb_ne_ob heq
              simp only [hnotov, if_false]
              have hread : readBytes m1 ob 0 (es * cap) =
                  .ok (oblk.take (es * cap)) := by
                simp [readBytes, hm1_ob, hlen_ge]
              rw [hread]
              exact writeBytes_eq m1 nb 0 (List.replicate (es * nc) 0) hm1_nb
                (oblk.take (es * cap)) (by rw [List.length_replicate, hbytes_len]; omega)
            have hmc := ExS.memcpy (p := Gen.prog) (s := ⟨l5, m1, false⟩)
              (evVarAt h5) (evVarAt h4') (evVarAt h6') rfl hmem
            have hsp := splice_replicate_tail (oblk.take (es * cap)) (es * nc) (es * cap)
              hbytes_len (by omega)
            have hmc' : ExS Gen.prog ⟨l5, m1, false⟩
                (.memcpy (.var 5) (.var 4) (.var 6)) .normal
                ⟨l5, m1.upd nb (oblk.take (es * cap)
                  ++ List.replicate (es * nc - es * cap) 0), false⟩ := by
              simpa [hsp] using hmc
            have hv : EvE Gen.prog ⟨l5, m1, false⟩ (.var 4) (.ptr ob 0) :=
              evVarAt h4'
            have hgt : EvE Gen.prog ⟨l5, m1, false⟩
                (.bin .gt (some IntTy.u64) (.var 6)
                  (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
                (boolVal true) :=
              EvE.bin (evVarAt h6') (evConstCastU64Zero (s := ⟨l5, m1, false⟩))
                (by rw [evalBin_gt_u64 (es * cap) 0 (by omega) (by decide),
                  decide_eq_true (by omega : 0 < es * cap)])
            have hcond : EvE Gen.prog ⟨l5, m1, false⟩
                (.land (.var 4)
                  (.bin .gt (some IntTy.u64) (.var 6)
                    (.cast IntTy.u64 (.const (.int IntTy.i32 0))))) (boolVal true) :=
              EvE.land_true hv (by simp [truthy]) hgt (truthy_boolVal true)
            exact ExS.ite (bc := true) hcond (truthy_boolVal true) hmc'
        -- after the copy, free the old block and store the new pointer
        let m2 := m1.upd nb (oblk.take (es * cap)
          ++ List.replicate (es * nc - es * cap) 0)
        have hm2_nb : m2 nb = some (oblk.take (es * cap)
            ++ List.replicate (es * nc - es * cap) 0) := by
          simp [m2, Mem.upd]
        have hm2_ob : m2 ob = some oblk := by
          simp [m2, Mem.upd, hob_ne_nb, hm1_ob]
        have hfree : ExS Gen.prog ⟨l5, m2, false⟩ rbFree .normal
            ⟨l5, m2.erase ob, false⟩ := by
          have hv : EvE Gen.prog ⟨l5, m2, false⟩ (.var 4) (.ptr ob 0) :=
            evVarAt h4'
          exact ExS.ite (bc := true) hv rfl
            (ExS.freeAny (p := Gen.prog) (s := ⟨l5, m2, false⟩) hv rfl hob_meta hm2_ob)
        let m3 := m2.erase ob
        have hm3_pp : m3 pp = some pblk := by
          simp [m3, Mem.erase, hpp_ne_ob]
          have hpp_ne_nb : pp ≠ nb := by
            intro heq
            rw [heq, hfresh] at hm
            simp at hm
          simp [m2, Mem.upd, hpp_ne_nb, hm1_pp]
        have hstore := exsStorePtrAt (lc := l5) (m := m3) (ro := false)
          (addrE := (.var 0)) (valE := (.var 5))
          (evVarAt h0') (evVarAt h5) rfl hm3_pp hpo
        have hstore' : ExS Gen.prog ⟨l5, m3, false⟩ rbStore .normal
            ⟨l5, m3.upd pp (splice pblk po (encodeLE 8 (ptrPack (.ptr nb 0)))), false⟩ := by
          simpa [rbStore] using hstore
        have holdb_le : es * cap ≤ es * nc := by
          by_cases he0 : es = 0
          · subst he0; simp
          · exact Nat.mul_le_mul_left es (Nat.le_trans hcaple hnc)
        have hlc8 : l5 8 = some (.int IntTy.u64 nc) := by
          simp [l5, l7, l6, l4, Locals.upd, h8]
        have hpost : ReservePost m (m3.upd pp (splice pblk po
              (encodeLE 8 (ptrPack (.ptr nb 0))))) pp po (.ptr ob 0) (es * cap)
            (es * nc) (.int IntTy.i32 1) := by
          refine Or.inr ⟨nb, oblk.take (es * cap) ++ List.replicate (es * nc - es * cap) 0,
            rfl, hfresh, (GlTF.C.Alloc.allocStep_success hal).2.1, ?_, ?_, ?_, ?_, ?_, ⟨pblk, hm, hpo, ?_⟩, ?_⟩
          · simp [allocMetaBlockId]; omega
          · simp [Mem.upd, hnb_ne_pp, m3, Mem.erase, Ne.symm hob_ne_nb, m2, hm2_nb]
          · rw [List.length_append, hbytes_len, List.length_replicate]
            omega
          · intro h; exact absurd h (by simp)
          · intro ob' oblk' heq hmob hle
            injection heq with hb ho
            have hobe : ob' = ob := hb.symm
            subst hobe
            have hoblk : oblk' = oblk := by
              rw [hm_ob] at hmob
              exact Option.some.inj hmob.symm
            refine ⟨?_, ?_⟩
            · simp [Mem.upd, Ne.symm hpp_ne_ob, m3, Mem.erase]
            · rw [hoblk]
          · simp [Mem.upd]
          · intro x hxpp hxnb hxob hxm
            have hxneob := by
              simp [reserveOldIds] at hxob
              exact hxob
            simp only [Mem.upd, if_neg hxpp]
            have h1 := GlTF.C.Alloc.allocStep_success_other hal hxm hxnb
            have h2 : m2 x = m1 x := by
              simp [m2, Mem.upd, hxnb]
            have h3 : m3 x = m2 x := by
              simp [m3, Mem.erase, hxneob]
            simp [h1, h2, h3]
        refine ⟨l5, .int IntTy.i32 1, m3.upd pp (splice pblk po
            (encodeLE 8 (ptrPack (.ptr nb 0)))), ?_, hlc8, hpost⟩
        exact ExS.seq hloadOld (ExS.seq hsetOld (ExS.seq hsetNew
          (ExS.seq hallocEx (ExS.seq hnull (ExS.seq hcopy (ExS.seq hfree
            (ExS.seq hstore' (ExS.ret (EvE.const _)))))))))

theorem reserve_bytes_grow_correct
    (lc : Locals) (m : Mem) (pp po es needed cap : Nat) (pblk : Block)
    (oldptr : Val)
    (h0 : lc 0 = some (.ptr pp po))
    (h1 : lc 1 = some (.int IntTy.u64 es))
    (h2 : lc 2 = some (.int IntTy.u64 needed))
    (h3 : lc 3 = some (.int IntTy.u64 cap))
    (hm : m pp = some pblk)
    (hpo : po + 8 ≤ pblk.length)
    (hptr : Fld pblk po (ptrPack oldptr))
    (hes : es < 18446744073709551616)
    (hneeded : needed < 18446744073709551616)
    (hcap : cap < 18446744073709551616)
    (holdmul : es * cap < 18446744073709551616)
    (hold : oldptr = .null ∨ ∃ ob oblk, oldptr = .ptr ob 0 ∧ ob < 4294967295 ∧
      m ob = some oblk ∧ es * cap ≤ oblk.length ∧ pp ≠ ob ∧ ob ≠ allocMetaBlockId)
    (hppmeta : pp ≠ allocMetaBlockId)
    (hlt : needed > cap) :
    ∃ lc' res nc m',
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__reserve_bytes.body
        (.ret (some res)) ⟨lc', m', false⟩ ∧
      lc' 8 = some (.int IntTy.u64 nc) ∧
      needed ≤ nc ∧ nc < 18446744073709551616 ∧
      ReservePost m m' pp po oldptr (es * cap) (es * nc) res := by
  obtain ⟨nc, lg, hgx, -, hnc1, hnc2, -, -, -, -⟩ := grow_cap_correct
    (frameLocals [0, 1] [.int IntTy.u64 cap, .int IntTy.u64 needed]) m cap needed
    hcap hneeded rfl rfl
  have hcall : ExS Gen.prog ⟨lc, m, false⟩ rbCall .normal
      ⟨lc.upd 8 (.int IntTy.u64 nc), m, false⟩ := by
    have hargs := EvArgs.cons
      (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) h3)
      (EvArgs.cons (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) h2) EvArgs.nil)
    exact ExS.call_dst (d := 8) (f := 104) (fn := Gen.tg3json__grow_cap)
      hargs rfl rfl hgx
  let l8 := lc.upd 8 (.int IntTy.u64 nc)
  have h8 : l8 8 = some (.int IntTy.u64 nc) := by simp [l8, Locals.upd]
  have h1' : l8 1 = some (.int IntTy.u64 es) := by simp [l8, Locals.upd, h1]
  have h2' : l8 2 = some (.int IntTy.u64 needed) := by simp [l8, Locals.upd, h2]
  have h3' : l8 3 = some (.int IntTy.u64 cap) := by simp [l8, Locals.upd, h3]
  -- the early `needed <= cap` test is false
  have hleEv : EvE Gen.prog ⟨lc, m, false⟩ rbLe (boolVal false) := by
    have h := EvE.bin (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) h2)
      (EvE.var (p := Gen.prog) (s := ⟨lc, m, false⟩) h3)
      (evalBin_le_u64 needed cap hneeded hcap)
    have hnf : (needed ≤ cap) = False := by simpa using hlt
    simpa [rbLe, hnf] using h
  have hleSkip : ExS Gen.prog ⟨lc, m, false⟩ (.ite rbLe rbRet1 .skip) .normal
      ⟨lc, m, false⟩ :=
    ExS.ite (bc := false) hleEv (truthy_boolVal false) ExS.skip
  -- evaluate the overflow check; either return 0 or continue
  by_cases hes0 : es = 0
  · subst hes0
    have hne : EvE Gen.prog ⟨l8, m, false⟩
        (.bin .ne (some IntTy.u64) (.var 1)
          (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal false) :=
      EvE.bin (evVarAt h1') (evConstCastU64Zero (s := ⟨l8, m, false⟩))
        (evalBin_ne_u64 0 0 (by omega) (by decide))
    have hcheck : EvE Gen.prog ⟨l8, m, false⟩ rbCheck (boolVal false) :=
      EvE.land_false hne (truthy_boolVal false)
    have hite : ExS Gen.prog ⟨l8, m, false⟩ (.ite rbCheck rbRet0 .skip) .normal
        ⟨l8, m, false⟩ :=
      ExS.ite (bc := false) hcheck (truthy_boolVal false) ExS.skip
    have hcaple : cap ≤ needed := Nat.le_of_lt hlt
    have hnewlt : 0 * nc < 18446744073709551616 := by omega
    have h0' : l8 0 = some (.ptr pp po) := by simp [l8, Locals.upd, h0]
    obtain ⟨lcT, res, mT, htail, hlc8T, hpost⟩ :=
      reserve_bytes_tail_correct l8 m pp po 0 needed cap nc pblk oldptr
        h0' h1' h3' h8 hm hpo hptr hes hcap (by omega) hold hppmeta hcaple hnc1 hnc2 hnewlt
    refine ⟨lcT, res, nc, mT, ?_, hlc8T, hnc1, hnc2, hpost⟩
    rw [reserve_bytes_body_eq]
    exact ExS.seq hleSkip (ExS.seq hcall (ExS.seq hite htail))
  · have hes0' : es ≠ 0 := hes0
    have hdiv := evReserveLimit l8 m false es h1' hes hes0'
    have hlim64 : 18446744073709551615 / es < 18446744073709551616 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have hneT : EvE Gen.prog ⟨l8, m, false⟩
        (.bin .ne (some IntTy.u64) (.var 1)
          (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal true) :=
      EvE.bin (evVarAt h1') (evConstCastU64Zero (s := ⟨l8, m, false⟩))
        (by rw [evalBin_ne_u64 es 0 hes (by decide), decide_eq_true hes0'])
    by_cases hbig : 18446744073709551615 / es < nc
    · have hcheckT : EvE Gen.prog ⟨l8, m, false⟩ rbCheck (boolVal true) :=
        EvE.land_bool hneT
          (EvE.bin (evVarAt h8) hdiv
            (by rw [evalBin_gt_u64 nc (18446744073709551615 / es) hnc2 hlim64,
              decide_eq_true hbig]))
      have hite : ExS Gen.prog ⟨l8, m, false⟩ (.ite rbCheck rbRet0 .skip)
          (.ret (some (.int IntTy.i32 0))) ⟨l8, m, false⟩ :=
        ExS.ite (bc := true) hcheckT (truthy_boolVal true)
          (ExS.ret (EvE.const _))
      refine ⟨l8, .int IntTy.i32 0, nc, m, ?_, h8, hnc1, hnc2, Or.inl ⟨rfl, rfl⟩⟩
      rw [reserve_bytes_body_eq]
      exact ExS.seq hleSkip (ExS.seq hcall (ExS.seq_ret hite))
    · have hncle : nc ≤ 18446744073709551615 / es := Nat.le_of_not_gt hbig
      have hnewlt : es * nc < 18446744073709551616 := by
        have h1 : nc * es ≤ 18446744073709551615 / es * es :=
          Nat.mul_le_mul_right es hncle
        have h2 : nc * es ≤ 18446744073709551615 :=
          Nat.le_trans h1 (Nat.div_mul_le_self _ _)
        exact Nat.lt_succ_of_le (by rw [Nat.mul_comm]; exact h2)
      have hcheckF : EvE Gen.prog ⟨l8, m, false⟩ rbCheck (boolVal false) :=
        EvE.land_bool hneT
          (EvE.bin (evVarAt h8) hdiv
            (by rw [evalBin_gt_u64 nc (18446744073709551615 / es) hnc2 hlim64,
              decide_eq_false (by omega : ¬ (18446744073709551615 / es < nc))]))
      have hite : ExS Gen.prog ⟨l8, m, false⟩ (.ite rbCheck rbRet0 .skip) .normal
          ⟨l8, m, false⟩ :=
        ExS.ite (bc := false) hcheckF (truthy_boolVal false) ExS.skip
      have hcaple : cap ≤ needed := Nat.le_of_lt hlt
      have h0' : l8 0 = some (.ptr pp po) := by simp [l8, Locals.upd, h0]
      obtain ⟨lcT, res, mT, htail, hlc8T, hpost⟩ :=
        reserve_bytes_tail_correct l8 m pp po es needed cap nc pblk oldptr
          h0' h1' h3' h8 hm hpo hptr hes hcap holdmul hold hppmeta hcaple hnc1 hnc2 hnewlt
      refine ⟨lcT, res, nc, mT, ?_, hlc8T, hnc1, hnc2, hpost⟩
      rw [reserve_bytes_body_eq]
      exact ExS.seq hleSkip (ExS.seq hcall (ExS.seq hite htail))

/-- Calling `tg3json__init_value` on a 24-byte value cell writes the null
    value and leaves all locals unchanged. -/
theorem init_value_call (lc : Locals) (m : Mem) (ob oo : Nat) (blk : Block)
    (a : Expr) (ha : EvE Gen.prog ⟨lc, m, false⟩ a (.ptr ob oo))
    (hm : m ob = some blk) (hoo : oo + 24 ≤ blk.length)
    (hmeta : ob ≠ allocMetaBlockId) :
    ExS Gen.prog ⟨lc, m, false⟩ (.call none 102 [a]) .normal
      ⟨lc, initValueMem m ob oo blk, false⟩ := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [a] [.ptr ob oo] :=
    EvArgs.cons ha EvArgs.nil
  obtain ⟨lf, hx, _⟩ := init_value_correct (frameLocals [0] [.ptr ob oo]) m ob oo blk
    (frameLocals1_0 _) hm hoo hmeta
  have hc := ExS.call (f := 102) (fn := Gen.tg3json__init_value) hargs rfl rfl hx
    (Or.inl rfl)
  simpa using hc

/-! ### Store and bit helpers -/

theorem evField8At (lc : Locals) (m : Mem) (ro : Bool) (ob oo : Nat) (blk : Block)
    (h0 : lc 0 = some (.ptr ob oo)) (hm : m ob = some blk)
    (hoo : oo + 24 ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.field (.field (.var 0) 8) 0) (.ptr ob (oo + 8)) := by
  have h1 : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) 8) (.ptr ob (oo + 8)) :=
    evFieldShift (he := EvE.var (s := ⟨lc, m, ro⟩) h0) hm (by omega)
  have h2 : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.field (.var 0) 8) 0)
      (.ptr ob (oo + 8 + 0)) :=
    evFieldShift (he := h1) hm (by omega)
  simpa using h2

theorem exsStoreI64At {lc : Locals} {m : Mem} {ro : Bool} {addrE valE : Expr}
    {b q : Nat} {blk : Block} {v : Nat}
    (ha : EvE Gen.prog ⟨lc, m, ro⟩ addrE (.ptr b q))
    (hv : EvE Gen.prog ⟨lc, m, ro⟩ valE (.int IntTy.i64 v))
    (hro : ro = false) (hm : m b = some blk) (hq : q + 8 ≤ blk.length) :
    ExS Gen.prog ⟨lc, m, ro⟩ (.store (.int IntTy.i64) addrE valE) .normal
      ⟨lc, m.upd b (splice blk q (encodeLE 8 v)), ro⟩ := by
  refine ExS.store ha hv hro ?_
  have h := store_int m b q blk hm IntTy.i64 v (by
    simpa [IntTy.bytes, IntTy.i64, IntTy.width] using hq)
  simpa [IntTy.bytes, IntTy.i64, IntTy.width] using h

theorem exsStoreF64At {lc : Locals} {m : Mem} {ro : Bool} {addrE valE : Expr}
    {b q : Nat} {blk : Block} {v : Nat}
    (ha : EvE Gen.prog ⟨lc, m, ro⟩ addrE (.ptr b q))
    (hv : EvE Gen.prog ⟨lc, m, ro⟩ valE (.f64 v))
    (hro : ro = false) (hm : m b = some blk) (hq : q + 8 ≤ blk.length) :
    ExS Gen.prog ⟨lc, m, ro⟩ (.store .f64 addrE valE) .normal
      ⟨lc, m.upd b (splice blk q (encodeLE 8 v)), ro⟩ := by
  refine ExS.store ha hv hro ?_
  have h' : q + (encodeLE 8 v).length ≤ blk.length := by rw [encodeLE_length]; exact hq
  have hw := writeBytes_eq m b q blk hm (encodeLE 8 v) h'
  simpa [C.store] using hw

theorem b64Bits_ofBits (z : Nat) (hz : z < 2 ^ 64) :
    b64Bits (Binary64.ofBits z) = z := by
  let bitSign := z / 2 ^ 63
  let bitExp := (z / 2 ^ 52) % 2048
  let bitMant := z % 2 ^ 52
  have hdecomp : z = bitSign * 2 ^ 63 + bitExp * 2 ^ 52 + bitMant := by
    dsimp [bitSign, bitExp, bitMant]; omega
  have hs2 : bitSign < 2 := by dsimp [bitSign]; omega
  have hm2 : bitMant < 2 ^ 52 := by dsimp [bitMant]; exact Nat.mod_lt _ (by decide)
  unfold b64Bits Binary64.ofBits
  have hsign : (decide (z / 2 ^ 63 % 2 = 1)) = decide (bitSign = 1) := by
    dsimp [bitSign]
    have : z / 2 ^ 63 % 2 = z / 2 ^ 63 := Nat.mod_eq_of_lt (by omega)
    rw [this]
  simp only [hsign]
  by_cases h1 : bitSign = 1
  · have hd : decide (bitSign = 1) = true := decide_eq_true h1
    simp only [hd, if_true]
    have hb1 : bitSign * 2 ^ 63 = 2 ^ 63 := by rw [h1]
    have hb2 : bitExp = (z / 2 ^ 52) % 2048 := rfl
    have hm2' : bitMant = z % 2 ^ 52 := rfl
    omega
  · have hd : decide (bitSign = 1) = false := decide_eq_false h1
    have h0 : bitSign = 0 := by omega
    simp only [hd, Bool.false_eq_true, if_false]
    have hb2 : bitExp = (z / 2 ^ 52) % 2048 := rfl
    have hm2' : bitMant = z % 2 ^ 52 := rfl
    omega

/-! ### The block written by `init_value` -/

def valInitBlock (blk : Block) (oo : Nat) : Block :=
  splice (splice (splice blk oo (encodeLE 4 0)) (oo + 8) (encodeLE 8 0))
    (oo + 16) (encodeLE 8 0)

theorem initValueMem_valInitBlock (m : Mem) (ob oo : Nat) (blk : Block) :
    initValueMem m ob oo blk = m.upd ob (valInitBlock blk oo) := rfl

theorem valInitBlock_length (blk : Block) (oo : Nat)
    (h : oo + 24 ≤ blk.length) :
    (valInitBlock blk oo).length = blk.length := by
  unfold valInitBlock
  have hlen1 : (splice blk oo (encodeLE 4 0)).length = blk.length :=
    splice_length _ _ _ (by rw [encodeLE_length]; omega)
  have hlen2 : (splice (splice blk oo (encodeLE 4 0)) (oo + 8) (encodeLE 8 0)).length =
      blk.length := by
    rw [splice_length _ _ _ (by rw [encodeLE_length]; omega), hlen1]
  rw [splice_length _ _ _ (by rw [encodeLE_length, hlen2]; omega), hlen2]

theorem valInitBlock_fld8 (blk : Block) (oo : Nat)
    (h : oo + 24 ≤ blk.length) :
    Fld (valInitBlock blk oo) (oo + 8) 0 := by
  have hlen1 : (splice blk oo (encodeLE 4 0)).length = blk.length :=
    splice_length _ _ _ (by rw [encodeLE_length]; omega)
  have hlen2 : (splice (splice blk oo (encodeLE 4 0)) (oo + 8) (encodeLE 8 0)).length =
      blk.length := by
    rw [splice_length _ _ _ (by rw [encodeLE_length]; omega), hlen1]
  have hf : Fld (splice (splice blk oo (encodeLE 4 0)) (oo + 8) (encodeLE 8 0))
      (oo + 8) 0 := by
    apply Fld.splice_same
    · rw [hlen1]; omega
    · decide
  have hf' : Fld (splice (splice (splice blk oo (encodeLE 4 0)) (oo + 8) (encodeLE 8 0))
      (oo + 16) (encodeLE 8 0)) (oo + 8) 0 := by
    apply Fld.splice_other (blk := splice (splice blk oo (encodeLE 4 0)) (oo + 8) (encodeLE 8 0))
      (o := oo + 16) (bs := encodeLE 8 0) hf
    · rw [encodeLE_length, hlen2]; omega
    · left; omega
  simpa [valInitBlock] using hf'

theorem valInitBlock_fld16 (blk : Block) (oo : Nat)
    (h : oo + 24 ≤ blk.length) :
    Fld (valInitBlock blk oo) (oo + 16) 0 := by
  have hlen1 : (splice blk oo (encodeLE 4 0)).length = blk.length :=
    splice_length _ _ _ (by rw [encodeLE_length]; omega)
  have hlen2 : (splice (splice blk oo (encodeLE 4 0)) (oo + 8) (encodeLE 8 0)).length =
      blk.length := by
    rw [splice_length _ _ _ (by rw [encodeLE_length]; omega), hlen1]
  unfold valInitBlock
  apply Fld.splice_same
  · rw [hlen2]; omega
  · decide

/-! ### `tg3json_value_init_null` -/

theorem value_init_null_correct (lc : Locals) (m : Mem) (ob oo : Nat) (blk : Block)
    (h0 : lc 0 = some (.ptr ob oo)) (hm : m ob = some blk)
    (hoo : oo + 24 ≤ blk.length) (hmeta : ob ≠ allocMetaBlockId) :
    ∃ lc', ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_value_init_null.body .normal
        ⟨lc', initValueMem m ob oo blk, false⟩ ∧
      ValAt (initValueMem m ob oo blk) ob oo .null [] ∧ lc' = lc := by
  have hcall := init_value_call lc m ob oo blk (.var 0) (EvE.var h0) hm hoo hmeta
  exact ⟨lc, by simpa [Gen.tg3json_value_init_null] using hcall,
    init_value_ValAt_null hm hoo hmeta, rfl⟩

/-! ### Array and object constructors -/

theorem valInit_type_store (lc : Locals) (m : Mem) (ob oo : Nat) (blk : Block)
    (code : Nat) (hcode : code < 256)
    (h0 : lc 0 = some (.ptr ob oo)) (hm : m ob = some blk)
    (hoo : oo + 24 ≤ blk.length) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.store (.int IntTy.u32) (.field (.var 0) 0)
        (.cast IntTy.u32 (.const (.int IntTy.i32 code)))) .normal
      ⟨lc, m.upd ob (splice blk oo (encodeLE 4 code)), false⟩ := by
  have haddr : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 0) 0) (.ptr ob (oo + 0)) :=
    evFieldShift (he := EvE.var h0) hm (by omega)
  have haddr' : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 0) 0) (.ptr ob oo) := by
    simpa using haddr
  have hval : EvE Gen.prog ⟨lc, m, false⟩
      (.cast IntTy.u32 (.const (.int IntTy.i32 code))) (.int IntTy.u32 code) :=
    EvE.cast (EvE.const _) (evalCast_u32_i32_small code hcode)
  exact exsStoreU32At haddr' hval rfl hm (by omega)

theorem valInitBlock_ty_length {blk : Block} {oo code : Nat}
    (h : oo + 24 ≤ blk.length) :
    (splice (valInitBlock blk oo) oo (encodeLE 4 code)).length = blk.length := by
  rw [splice_length _ _ _ (by rw [encodeLE_length, valInitBlock_length blk oo h]; omega),
    valInitBlock_length blk oo h]

theorem valInitBlock_ty_fld32 {blk : Block} {oo code : Nat}
    (h : oo + 24 ≤ blk.length) (hc : code < 4294967296) :
    Fld32 (splice (valInitBlock blk oo) oo (encodeLE 4 code)) oo code := by
  apply Fld32.splice_same
  · rw [valInitBlock_length blk oo h]; omega
  · exact hc

theorem valInitBlock_ty_fld8 {blk : Block} {oo code : Nat}
    (h : oo + 24 ≤ blk.length) :
    Fld (splice (valInitBlock blk oo) oo (encodeLE 4 code)) (oo + 8) 0 := by
  have hf := valInitBlock_fld8 blk oo h
  apply Fld.splice_other (blk := valInitBlock blk oo) (o := oo)
    (bs := encodeLE 4 code) hf
  · rw [encodeLE_length, valInitBlock_length blk oo h]; omega
  · right; rw [encodeLE_length]; omega

theorem valInitBlock_ty_fld16 {blk : Block} {oo code : Nat}
    (h : oo + 24 ≤ blk.length) :
    Fld (splice (valInitBlock blk oo) oo (encodeLE 4 code)) (oo + 16) 0 := by
  have hf := valInitBlock_fld16 blk oo h
  apply Fld.splice_other (blk := valInitBlock blk oo) (o := oo)
    (bs := encodeLE 4 code) hf
  · rw [encodeLE_length, valInitBlock_length blk oo h]; omega
  · right; rw [encodeLE_length]; omega

theorem value_init_array_correct (lc : Locals) (m : Mem) (ob oo : Nat) (blk : Block)
    (h0 : lc 0 = some (.ptr ob oo)) (hm : m ob = some blk)
    (hoo : oo + 24 ≤ blk.length) (hmeta : ob ≠ allocMetaBlockId) :
    ∃ lc',
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_value_init_array.body .normal
        ⟨lc', m.upd ob (splice (valInitBlock blk oo) oo (encodeLE 4 5)), false⟩ ∧
      ValAt (m.upd ob (splice (valInitBlock blk oo) oo (encodeLE 4 5))) ob oo
        (.array []) [] := by
  have hcall := init_value_call lc m ob oo blk (.var 0) (EvE.var h0) hm hoo hmeta
  have hm1 : (initValueMem m ob oo blk) ob = some (valInitBlock blk oo) := by
    simp [initValueMem_valInitBlock, valInitBlock, Mem.upd]
  have hty := valInit_type_store lc (initValueMem m ob oo blk) ob oo
    (valInitBlock blk oo) 5 (by decide) h0 hm1 (by
      rw [valInitBlock_length blk oo hoo]; exact hoo)
  have hm2 : ((initValueMem m ob oo blk).upd ob
      (splice (valInitBlock blk oo) oo (encodeLE 4 5))) =
      m.upd ob (splice (valInitBlock blk oo) oo (encodeLE 4 5)) := by
    simp [initValueMem_valInitBlock]
  have hbody : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_value_init_array.body .normal
      ⟨lc, m.upd ob (splice (valInitBlock blk oo) oo (encodeLE 4 5)), false⟩ := by
    rw [show Gen.tg3json_value_init_array.body =
      .seq (.call none 102 [(.var 0)])
        (.store (.int IntTy.u32) (.field (.var 0) 0)
          (.cast IntTy.u32 (.const (.int IntTy.i32 5)))) from rfl]
    have hty' : ExS Gen.prog ⟨lc, initValueMem m ob oo blk, false⟩
        (.store (.int IntTy.u32) (.field (.var 0) 0)
          (.cast IntTy.u32 (.const (.int IntTy.i32 5)))) .normal
        ⟨lc, m.upd ob (splice (valInitBlock blk oo) oo (encodeLE 4 5)), false⟩ := by
      simpa [hm2] using hty
    exact ExS.seq hcall hty'
  have hv := ValAt.array_nil
    (m := m.upd ob (splice (valInitBlock blk oo) oo (encodeLE 4 5)))
    (b := ob) (o := oo) (blk := splice (valInitBlock blk oo) oo (encodeLE 4 5))
    (by simp [Mem.upd]) hmeta
    (by rw [splice_length _ _ _ (by rw [encodeLE_length, valInitBlock_length blk oo hoo]; omega),
      valInitBlock_length blk oo hoo]; exact hoo)
    (valInitBlock_ty_fld32 (code := 5) hoo (by decide))
    (valInitBlock_ty_fld8 (blk := blk) (oo := oo) (code := 5) hoo)
    (valInitBlock_ty_fld16 (blk := blk) (oo := oo) (code := 5) hoo)
  exact ⟨lc, hbody, hv⟩

theorem value_init_object_correct (lc : Locals) (m : Mem) (ob oo : Nat) (blk : Block)
    (h0 : lc 0 = some (.ptr ob oo)) (hm : m ob = some blk)
    (hoo : oo + 24 ≤ blk.length) (hmeta : ob ≠ allocMetaBlockId) :
    ∃ lc',
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_value_init_object.body .normal
        ⟨lc', m.upd ob (splice (valInitBlock blk oo) oo (encodeLE 4 6)), false⟩ ∧
      ValAt (m.upd ob (splice (valInitBlock blk oo) oo (encodeLE 4 6))) ob oo
        (.object []) [] := by
  have hcall := init_value_call lc m ob oo blk (.var 0) (EvE.var h0) hm hoo hmeta
  have hm1 : (initValueMem m ob oo blk) ob = some (valInitBlock blk oo) := by
    simp [initValueMem_valInitBlock, valInitBlock, Mem.upd]
  have hty := valInit_type_store lc (initValueMem m ob oo blk) ob oo
    (valInitBlock blk oo) 6 (by decide) h0 hm1 (by
      rw [valInitBlock_length blk oo hoo]; exact hoo)
  have hm2 : ((initValueMem m ob oo blk).upd ob
      (splice (valInitBlock blk oo) oo (encodeLE 4 6))) =
      m.upd ob (splice (valInitBlock blk oo) oo (encodeLE 4 6)) := by
    simp [initValueMem_valInitBlock]
  have hbody : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_value_init_object.body .normal
      ⟨lc, m.upd ob (splice (valInitBlock blk oo) oo (encodeLE 4 6)), false⟩ := by
    rw [show Gen.tg3json_value_init_object.body =
      .seq (.call none 102 [(.var 0)])
        (.store (.int IntTy.u32) (.field (.var 0) 0)
          (.cast IntTy.u32 (.const (.int IntTy.i32 6)))) from rfl]
    have hty' : ExS Gen.prog ⟨lc, initValueMem m ob oo blk, false⟩
        (.store (.int IntTy.u32) (.field (.var 0) 0)
          (.cast IntTy.u32 (.const (.int IntTy.i32 6)))) .normal
        ⟨lc, m.upd ob (splice (valInitBlock blk oo) oo (encodeLE 4 6)), false⟩ := by
      simpa [hm2] using hty
    exact ExS.seq hcall hty'
  have hv := ValAt.object_nil
    (m := m.upd ob (splice (valInitBlock blk oo) oo (encodeLE 4 6)))
    (b := ob) (o := oo) (blk := splice (valInitBlock blk oo) oo (encodeLE 4 6))
    (by simp [Mem.upd]) hmeta
    (by rw [splice_length _ _ _ (by rw [encodeLE_length, valInitBlock_length blk oo hoo]; omega),
      valInitBlock_length blk oo hoo]; exact hoo)
    (valInitBlock_ty_fld32 (code := 6) hoo (by decide))
    (valInitBlock_ty_fld8 (blk := blk) (oo := oo) (code := 6) hoo)
    (valInitBlock_ty_fld16 (blk := blk) (oo := oo) (code := 6) hoo)
  exact ⟨lc, hbody, hv⟩

/-! ### Bool, int and real constructors -/

theorem value_init_bool_correct (lc : Locals) (m : Mem) (ob oo : Nat) (blk : Block)
    (b : Nat)
    (h0 : lc 0 = some (.ptr ob oo)) (h1 : lc 1 = some (.int IntTy.i32 b))
    (hm : m ob = some blk) (hoo : oo + 24 ≤ blk.length)
    (hmeta : ob ≠ allocMetaBlockId) :
    let B1 := splice (valInitBlock blk oo) oo (encodeLE 4 1)
    let bv := if (b != 0) then 1 else 0
    let B2 := splice B1 (oo + 8) (encodeLE 4 bv)
    ∃ lc',
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_value_init_bool.body .normal
        ⟨lc', m.upd ob B2, false⟩ ∧
      ValAt (m.upd ob B2) ob oo (.bool (b != 0)) [] := by
  intro B1 bv B2
  let B0 := valInitBlock blk oo
  have hInit := init_value_call lc m ob oo blk (.var 0) (EvE.var h0) hm hoo hmeta
  have hlenB0 : B0.length = blk.length := valInitBlock_length blk oo hoo
  have hlenB1 : B1.length = blk.length := by
    dsimp [B1, B0]
    rw [splice_length _ _ _ (by rw [encodeLE_length, valInitBlock_length blk oo hoo]; omega),
      valInitBlock_length blk oo hoo]
  have hm1B0 : (initValueMem m ob oo blk) ob = some B0 := by
    simp [B0, initValueMem_valInitBlock, valInitBlock, Mem.upd]
  have htyRaw := valInit_type_store lc (initValueMem m ob oo blk) ob oo B0
    1 (by decide) h0 hm1B0 (by rw [hlenB0]; exact hoo)
  have hmTy : (initValueMem m ob oo blk).upd ob B1 = m.upd ob B1 := by
    simp [B1, B0, initValueMem_valInitBlock]
  have hty : ExS Gen.prog ⟨lc, initValueMem m ob oo blk, false⟩
      (.store (.int IntTy.u32) (.field (.var 0) 0)
        (.cast IntTy.u32 (.const (.int IntTy.i32 1)))) .normal
      ⟨lc, m.upd ob B1, false⟩ := by
    simpa [B1, B0, hmTy] using htyRaw
  let m1 := m.upd ob B1
  have hm1 : m1 ob = some B1 := by simp [m1, Mem.upd]
  have hooB1 : oo + 24 ≤ B1.length := by rw [hlenB1]; exact hoo
  have haddr := evField8At lc m1 false ob oo B1 h0 hm1 hooB1
  have hboolEv : EvE Gen.prog ⟨lc, m1, false⟩
      (.cond (.var 1) (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0)))
      (.int IntTy.i32 bv) := by
    by_cases hb : b = 0
    · have hv : (b != 0) = false := by simp [hb]
      have htruth : truthy (.int IntTy.i32 b) = .ok false := by simp [truthy, hb]
      have hbr : EvE Gen.prog ⟨lc, m1, false⟩ (.const (.int IntTy.i32 0))
          (.int IntTy.i32 bv) := by
        dsimp [bv]; rw [hv]; exact EvE.const _
      simpa [hv] using EvE.cond (EvE.var h1) htruth hbr
    · have hv : (b != 0) = true := by simp [hb]
      have htruth : truthy (.int IntTy.i32 b) = .ok true := by simp [truthy, hb]
      have hbr : EvE Gen.prog ⟨lc, m1, false⟩ (.const (.int IntTy.i32 1))
          (.int IntTy.i32 bv) := by
        dsimp [bv]; rw [hv]; exact EvE.const _
      simpa [hv] using EvE.cond (EvE.var h1) htruth hbr
  have hbv : bv < 4294967296 := by
    dsimp [bv]; split <;> omega
  have hbstore := exsStoreI32At haddr hboolEv rfl hm1 (by rw [hlenB1]; omega)
  have hbstore' : ExS Gen.prog ⟨lc, m1, false⟩
      (.store (.int IntTy.i32) (.field (.field (.var 0) 8) 0)
        (.cond (.var 1) (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0)))) .normal
      ⟨lc, m.upd ob B2, false⟩ := by
    simpa [m1, B2, Mem.upd_upd_same] using hbstore
  have hbody : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_value_init_bool.body .normal
      ⟨lc, m.upd ob B2, false⟩ := by
    rw [show Gen.tg3json_value_init_bool.body =
      .seq (.call none 102 [(.var 0)])
        (.seq
          (.store (.int IntTy.u32) (.field (.var 0) 0)
            (.cast IntTy.u32 (.const (.int IntTy.i32 1))))
          (.store (.int IntTy.i32) (.field (.field (.var 0) 8) 0)
            (.cond (.var 1) (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0))))) from rfl]
    exact ExS.seq hInit (ExS.seq hty (by simpa [m1] using hbstore'))
  have hlenB2 : B2.length = blk.length := by
    dsimp [B2]
    rw [splice_length _ _ _ (by rw [encodeLE_length]; omega), hlenB1]
  have hmB2 : (m.upd ob B2) ob = some B2 := by simp [Mem.upd]
  have hfTy : Fld32 B2 oo 1 := by
    have hf := valInitBlock_ty_fld32 (blk := blk) (oo := oo) (code := 1) hoo (by decide)
    apply Fld32.splice_other (blk := B1) (o := oo + 8) (bs := encodeLE 4 bv) hf
    · rw [encodeLE_length, hlenB1]; omega
    · left; omega
  have hfVal : Fld32 B2 (oo + 8) bv := by
    dsimp [B2]
    apply Fld32.splice_same
    · rw [hlenB1]; omega
    · exact hbv
  have hvAt := ValAt.bool (m := m.upd ob B2) (b := ob) (o := oo) (blk := B2)
    hmB2 hmeta (by rw [hlenB2]; exact hoo) hfTy hfVal
  exact ⟨lc, hbody, by simpa using hvAt⟩

theorem value_init_int_correct (lc : Locals) (m : Mem) (ob oo : Nat) (blk : Block)
    (n : Int)
    (h0 : lc 0 = some (.ptr ob oo))
    (h1 : lc 1 = some (.int IntTy.i64 (IntTy.i64.wrap n)))
    (hm : m ob = some blk) (hoo : oo + 24 ≤ blk.length)
    (hmeta : ob ≠ allocMetaBlockId) :
    let B1 := splice (valInitBlock blk oo) oo (encodeLE 4 2)
    let B2 := splice B1 (oo + 8) (encodeLE 8 (IntTy.i64.wrap n))
    ∃ lc',
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_value_init_int.body .normal
        ⟨lc', m.upd ob B2, false⟩ ∧
      ValAt (m.upd ob B2) ob oo (.int n) [] := by
  intro B1 B2
  let B0 := valInitBlock blk oo
  have hInit := init_value_call lc m ob oo blk (.var 0) (EvE.var h0) hm hoo hmeta
  have hlenB0 : B0.length = blk.length := valInitBlock_length blk oo hoo
  have hlenB1 : B1.length = blk.length := by
    dsimp [B1, B0]
    rw [splice_length _ _ _ (by rw [encodeLE_length, valInitBlock_length blk oo hoo]; omega),
      valInitBlock_length blk oo hoo]
  have hm1B0 : (initValueMem m ob oo blk) ob = some B0 := by
    simp [B0, initValueMem_valInitBlock, valInitBlock, Mem.upd]
  have htyRaw := valInit_type_store lc (initValueMem m ob oo blk) ob oo B0
    2 (by decide) h0 hm1B0 (by rw [hlenB0]; exact hoo)
  have hmTy : (initValueMem m ob oo blk).upd ob B1 = m.upd ob B1 := by
    simp [B1, B0, initValueMem_valInitBlock]
  have hty : ExS Gen.prog ⟨lc, initValueMem m ob oo blk, false⟩
      (.store (.int IntTy.u32) (.field (.var 0) 0)
        (.cast IntTy.u32 (.const (.int IntTy.i32 2)))) .normal
      ⟨lc, m.upd ob B1, false⟩ := by
    simpa [B1, B0, hmTy] using htyRaw
  let m1 := m.upd ob B1
  have hm1 : m1 ob = some B1 := by simp [m1, Mem.upd]
  have hooB1 : oo + 24 ≤ B1.length := by rw [hlenB1]; exact hoo
  have haddr := evField8At lc m1 false ob oo B1 h0 hm1 hooB1
  have hstore := exsStoreI64At haddr (EvE.var h1) rfl hm1 (by rw [hlenB1]; omega)
  have hstore' : ExS Gen.prog ⟨lc, m1, false⟩
      (.store (.int IntTy.i64) (.field (.field (.var 0) 8) 0) (.var 1)) .normal
      ⟨lc, m.upd ob B2, false⟩ := by
    simpa [m1, B2, Mem.upd_upd_same] using hstore
  have hbody : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_value_init_int.body .normal
      ⟨lc, m.upd ob B2, false⟩ := by
    rw [show Gen.tg3json_value_init_int.body =
      .seq (.call none 102 [(.var 0)])
        (.seq
          (.store (.int IntTy.u32) (.field (.var 0) 0)
            (.cast IntTy.u32 (.const (.int IntTy.i32 2))))
          (.store (.int IntTy.i64) (.field (.field (.var 0) 8) 0) (.var 1))) from rfl]
    exact ExS.seq hInit (ExS.seq hty (by simpa [m1] using hstore'))
  exact ⟨lc, hbody, by
    have hlenB2 : B2.length = blk.length := by
      dsimp [B2]
      rw [splice_length _ _ _ (by rw [encodeLE_length]; omega), hlenB1]
    have hfTy : Fld32 B2 oo 2 := by
      have hf := valInitBlock_ty_fld32 (blk := blk) (oo := oo) (code := 2) hoo (by decide)
      apply Fld32.splice_other (blk := B1) (o := oo + 8)
        (bs := encodeLE 8 (IntTy.i64.wrap n)) hf
      · rw [encodeLE_length, hlenB1]; omega
      · left; omega
    have hfVal : Fld B2 (oo + 8) (IntTy.i64.wrap n) := by
      dsimp [B2]
      apply Fld.splice_same
      · rw [hlenB1]; omega
      · exact d64_i64_wrap_lt n
    exact ValAt.int (m := m.upd ob B2) (b := ob) (o := oo) (blk := B2) (n := n)
      (by simp [Mem.upd]) hmeta (by rw [hlenB2]; exact hoo) hfTy hfVal⟩

theorem value_init_real_correct (lc : Locals) (m : Mem) (ob oo : Nat) (blk : Block)
    (bits : Nat) (hbits : bits < 18446744073709551616)
    (h0 : lc 0 = some (.ptr ob oo))
    (h1 : lc 1 = some (.f64 bits))
    (hm : m ob = some blk) (hoo : oo + 24 ≤ blk.length)
    (hmeta : ob ≠ allocMetaBlockId) :
    let B1 := splice (valInitBlock blk oo) oo (encodeLE 4 3)
    let B2 := splice B1 (oo + 8) (encodeLE 8 bits)
    ∃ lc',
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_value_init_real.body .normal
        ⟨lc', m.upd ob B2, false⟩ ∧
      ValAt (m.upd ob B2) ob oo (.real (Binary64.ofBits bits)) [] := by
  intro B1 B2
  let B0 := valInitBlock blk oo
  have hInit := init_value_call lc m ob oo blk (.var 0) (EvE.var h0) hm hoo hmeta
  have hlenB0 : B0.length = blk.length := valInitBlock_length blk oo hoo
  have hlenB1 : B1.length = blk.length := by
    dsimp [B1, B0]
    rw [splice_length _ _ _ (by rw [encodeLE_length, valInitBlock_length blk oo hoo]; omega),
      valInitBlock_length blk oo hoo]
  have hm1B0 : (initValueMem m ob oo blk) ob = some B0 := by
    simp [B0, initValueMem_valInitBlock, valInitBlock, Mem.upd]
  have htyRaw := valInit_type_store lc (initValueMem m ob oo blk) ob oo B0
    3 (by decide) h0 hm1B0 (by rw [hlenB0]; exact hoo)
  have hmTy : (initValueMem m ob oo blk).upd ob B1 = m.upd ob B1 := by
    simp [B1, B0, initValueMem_valInitBlock]
  have hty : ExS Gen.prog ⟨lc, initValueMem m ob oo blk, false⟩
      (.store (.int IntTy.u32) (.field (.var 0) 0)
        (.cast IntTy.u32 (.const (.int IntTy.i32 3)))) .normal
      ⟨lc, m.upd ob B1, false⟩ := by
    simpa [B1, B0, hmTy] using htyRaw
  let m1 := m.upd ob B1
  have hm1 : m1 ob = some B1 := by simp [m1, Mem.upd]
  have hooB1 : oo + 24 ≤ B1.length := by rw [hlenB1]; exact hoo
  have haddr := evField8At lc m1 false ob oo B1 h0 hm1 hooB1
  have hstore := exsStoreF64At haddr (EvE.var h1) rfl hm1 (by rw [hlenB1]; omega)
  have hstore' : ExS Gen.prog ⟨lc, m1, false⟩
      (.store .f64 (.field (.field (.var 0) 8) 0) (.var 1)) .normal
      ⟨lc, m.upd ob B2, false⟩ := by
    simpa [m1, B2, Mem.upd_upd_same] using hstore
  have hbody : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_value_init_real.body .normal
      ⟨lc, m.upd ob B2, false⟩ := by
    rw [show Gen.tg3json_value_init_real.body =
      .seq (.call none 102 [(.var 0)])
        (.seq
          (.store (.int IntTy.u32) (.field (.var 0) 0)
            (.cast IntTy.u32 (.const (.int IntTy.i32 3))))
          (.store .f64 (.field (.field (.var 0) 8) 0) (.var 1))) from rfl]
    exact ExS.seq hInit (ExS.seq hty (by simpa [m1] using hstore'))
  exact ⟨lc, hbody, by
    have hlenB2 : B2.length = blk.length := by
      dsimp [B2]
      rw [splice_length _ _ _ (by rw [encodeLE_length]; omega), hlenB1]
    have hfTy : Fld32 B2 oo 3 := by
      have hf := valInitBlock_ty_fld32 (blk := blk) (oo := oo) (code := 3) hoo (by decide)
      apply Fld32.splice_other (blk := B1) (o := oo + 8) (bs := encodeLE 8 bits) hf
      · rw [encodeLE_length, hlenB1]; omega
      · left; omega
    have hfVal : Fld B2 (oo + 8) (b64Bits (Binary64.ofBits bits)) := by
      rw [b64Bits_ofBits bits (by simpa using hbits)]
      dsimp [B2]
      apply Fld.splice_same
      · rw [hlenB1]; omega
      · exact hbits
    exact ValAt.real (m := m.upd ob B2) (b := ob) (o := oo) (blk := B2)
      (x := Binary64.ofBits bits)
      (by simp [Mem.upd]) hmeta (by rw [hlenB2]; exact hoo) hfTy hfVal⟩

theorem take_length_succ (l : List UInt8) : List.take (l.length + 1) (l ++ [0]) = l ++ [0] := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih]

/-! ### `tg3json_value_init_string_n` -/

/-- Full refinement of `tg3json_value_init_string_n` including the null/empty fallback:
    the value cell becomes a `ValAt.string` whose NUL-terminated bytes live in
    a fresh block allocated by `tg3json__strndup_local`.  `m2` is the memory
    after the allocation (as in `halloc`). -/
theorem value_init_string_n_correct
    (lc : Locals) (m : Mem) (ob oo sb so : Nat) (blk sblk : Block) (len : Nat)
    (h0 : lc 0 = some (.ptr ob oo))
    (h1 : lc 1 = some (.ptr sb so) ∨
      (lc 1 = some .null ∧ sb = 4096 ∧ so = 5375 ∧ len = 0))
    (h2 : lc 2 = some (.int IntTy.u64 len))
    (hm : m ob = some blk) (hoo : oo + 24 ≤ blk.length)
    (hms : m sb = some sblk) (hso : so + len ≤ sblk.length)
    (hsbne : sb ≠ ob) (hmeta : ob ≠ allocMetaBlockId)
    (hsmeta : sb ≠ allocMetaBlockId)
    (hlt : len + 1 < 18446744073709551616)
    (halloc : allocStep (m.upd ob (splice (valInitBlock blk oo) oo (encodeLE 4 4)))
      (len + 1) = .ok (some nb, m2)) :
    let B0 := valInitBlock blk oo
    let B1 := splice B0 oo (encodeLE 4 4)
    let bytes := (sblk.drop so).take len
    let B2 := splice B1 (oo + 8) (encodeLE 8 (ptrPack (.ptr nb 0)))
    let B3 := splice B2 (oo + 16) (encodeLE 8 len)
    ∃ lc',
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_value_init_string_n.body (.ret (some (.int IntTy.i32 1)))
        ⟨lc', (m2.upd nb (bytes ++ [0])).upd ob B3, false⟩ ∧
      ValAt ((m2.upd nb (bytes ++ [0])).upd ob B3) ob oo (.string bytes) [nb] := by
  intro B0 B1 bytes B2 B3
  have hlenB0 : B0.length = blk.length := valInitBlock_length blk oo hoo
  have hlenB1 : B1.length = blk.length := by
    dsimp [B1, B0]
    rw [splice_length _ _ _ (by rw [encodeLE_length, valInitBlock_length blk oo hoo]; omega),
      valInitBlock_length blk oo hoo]
  have hm1B0 : (initValueMem m ob oo blk) ob = some B0 := by
    simp [B0, initValueMem_valInitBlock, valInitBlock, Mem.upd]
  have hoo8 : oo + 8 ≤ B1.length := by rw [hlenB1]; omega
  have hoo16 : oo + 16 ≤ B1.length := by rw [hlenB1]; omega
  have hlenB2 : B2.length = blk.length := by
    dsimp [B2, B1]
    rw [splice_length _ _ _ (by rw [encodeLE_length, hlenB1]; omega), hlenB1]
  have hlenB3 : B3.length = blk.length := by
    dsimp [B3, B2]
    rw [splice_length _ _ _ (by rw [encodeLE_length, hlenB2]; omega), hlenB2]
  have hInit := init_value_call lc m ob oo blk (.var 0) (EvE.var h0) hm hoo hmeta
  have htyRaw := valInit_type_store lc (initValueMem m ob oo blk) ob oo B0
    4 (by decide) h0 hm1B0 (by rw [hlenB0]; exact hoo)
  have hmB1 : (initValueMem m ob oo blk).upd ob B1 = m.upd ob B1 := by
    simp [initValueMem_valInitBlock, B0, valInitBlock, Mem.upd, B1]
  have hty : ExS Gen.prog ⟨lc, initValueMem m ob oo blk, false⟩
      (.store (.int IntTy.u32) (.field (.var 0) 0)
        (.cast IntTy.u32 (.const (.int IntTy.i32 4)))) .normal
      ⟨lc, m.upd ob B1, false⟩ := by
    simpa [B1, B0, hmB1] using htyRaw
  -- the strndup call
  have hcond1 : EvE Gen.prog ⟨lc, m.upd ob B1, false⟩
      (.cond (.var 1) (.var 1) (.const (.ptr 4096 5375))) (.ptr sb so) := by
    rcases h1 with h | ⟨h, rfl, rfl, _⟩
    · exact EvE.cond_true (EvE.var h) (by simp [truthy]) rfl (EvE.var h)
    · exact EvE.cond (bc := false) (EvE.var h) rfl (EvE.const _)
  have hcond2 : EvE Gen.prog ⟨lc, m.upd ob B1, false⟩
      (.cond (.var 1) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
      (.int IntTy.u64 len) := by
    rcases h1 with h | ⟨h, _, _, rfl⟩
    · exact EvE.cond_true (EvE.var h) (by simp [truthy]) rfl (EvE.var h2)
    · exact EvE.cond (bc := false) (EvE.var h) rfl
        (EvE.cast (EvE.const (.int IntTy.i32 0)) rfl)
  have hmsB1 : (m.upd ob B1) sb = some sblk := by
    simp [Mem.upd, hsbne]
    exact hms
  have hbytes_len : bytes.length = len := by
    simp only [bytes, List.length_take, List.length_drop]
    omega
  obtain ⟨hfresh, hnb_lt, hm2_nb_rep⟩ := allocStep_success_block halloc
  have hm2_nb : m2 nb = some (List.replicate (len + 1) 0) := by simpa using hm2_nb_rep
  have hsbne_nb : sb ≠ nb := by
    intro heq
    rw [heq, hfresh] at hmsB1
    simp at hmsB1
  have hcellB1 : (m.upd ob B1) ob = some B1 := by
    simp [Mem.upd, B1]
  have hne_nb : ob ≠ nb := by
    intro heq
    subst heq
    rw [hcellB1] at hfresh
    simp at hfresh
  have hnbne : nb ≠ ob := Ne.symm hne_nb
  have hbodyS := strndup_local_success (frameLocals [0, 1] [.ptr sb so, .int IntTy.u64 len])
    (m.upd ob B1) m2 sb so len nb sblk
    (by rfl) (by rfl) hmsB1 hso hlt hsmeta halloc
  dsimp only at hbodyS
  obtain ⟨lf, hbodyS, hlf, hmS_nb, hS_fresh, hS_m2, hS_bytes, hS_other⟩ := hbodyS
  have hargs : EvArgs Gen.prog ⟨lc, m.upd ob B1, false⟩
      [(.cond (.var 1) (.var 1) (.const (.ptr 4096 5375))),
       (.cond (.var 1) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))]
      [(.ptr sb so), (.int IntTy.u64 len)] :=
    EvArgs.cons hcond1 (EvArgs.cons hcond2 EvArgs.nil)
  have hcall : ExS Gen.prog ⟨lc, m.upd ob B1, false⟩
      (.call (some 3) 253 [(.cond (.var 1) (.var 1) (.const (.ptr 4096 5375))),
        (.cond (.var 1) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))])
      .normal ⟨lc.upd 3 (.ptr nb 0), m2.upd nb (bytes ++ [0]), false⟩ := by
    have hx := ExS.call_dst (d := 3) (f := 253) (fn := Gen.tg3json__strndup_local)
      hargs rfl rfl hbodyS
    simpa [bytes] using hx
  -- memory after the strndup call
  have hm2_other_ob : m2 ob = (m.upd ob B1) ob := by
    exact GlTF.C.Alloc.allocStep_success_other halloc hmeta hne_nb
  have hmS : (m2.upd nb (bytes ++ [0])) ob = some B1 := by
    rw [show (m2.upd nb (bytes ++ [0])) ob = m2 ob from by simp [Mem.upd, hne_nb]]
    rw [hm2_other_ob, hcellB1]
  -- value->u.string.ptr = dst
  have hl3 : (lc.upd 3 (.ptr nb 0)) 3 = some (.ptr nb 0) := by simp [Locals.upd]
  have h0l : (lc.upd 3 (.ptr nb 0)) 0 = some (.ptr ob oo) := by simp [Locals.upd, h0]
  have hv3 : EvE Gen.prog ⟨lc.upd 3 (.ptr nb 0), m2.upd nb (bytes ++ [0]), false⟩
      (.var 3) (.ptr nb 0) := evVarAt hl3
  have haddr8 : EvE Gen.prog ⟨lc.upd 3 (.ptr nb 0), m2.upd nb (bytes ++ [0]), false⟩
      (.field (.field (.field (.var 0) 8) 0) 0) (.ptr ob (oo + 8)) := by
    have h := evField8Chain (rr := false) (o := 0) h0l hmS (by omega)
    simpa using h
  have hstorePtr := exsStorePtrAt (lc := lc.upd 3 (.ptr nb 0))
    (m := m2.upd nb (bytes ++ [0])) (ro := false)
    (addrE := (.field (.field (.field (.var 0) 8) 0) 0)) (valE := (.var 3))
    haddr8 hv3 rfl hmS (by have hq := hoo16; omega)
  -- the memory after the ptr store
  have hmB2 : ((m2.upd nb (bytes ++ [0])).upd ob
      (splice B1 (oo + 8) (encodeLE 8 (ptrPack (.ptr nb 0))))) ob = some B2 := by
    simp [Mem.upd, B2, hne_nb]
  -- !dst is false → skip
  have hv3' : EvE Gen.prog ⟨lc.upd 3 (.ptr nb 0),
      (m2.upd nb (bytes ++ [0])).upd ob B2, false⟩ (.var 3) (.ptr nb 0) := evVarAt hl3
  have hnot : EvE Gen.prog ⟨lc.upd 3 (.ptr nb 0),
      (m2.upd nb (bytes ++ [0])).upd ob B2, false⟩
      (.un .lnot IntTy.i32 (.var 3)) (boolVal false) :=
    evLnotPtr hv3'
  have hskip : ExS Gen.prog ⟨lc.upd 3 (.ptr nb 0),
      (m2.upd nb (bytes ++ [0])).upd ob B2, false⟩
      (.ite (.un .lnot IntTy.i32 (.var 3))
        (.seq (.call none 102 [(.var 0)]) (.ret (some (.const (.int IntTy.i32 0))))) .skip)
      .normal ⟨lc.upd 3 (.ptr nb 0), (m2.upd nb (bytes ++ [0])).upd ob B2, false⟩ :=
    ExS.ite (bc := false) hnot (truthy_boolVal false) ExS.skip
  -- value->u.string.len = str ? len : 0
  have hcond3 : EvE Gen.prog ⟨lc.upd 3 (.ptr nb 0),
      (m2.upd nb (bytes ++ [0])).upd ob B2, false⟩
      (.cond (.var 1) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
      (.int IntTy.u64 len) := by
    rcases h1 with h | ⟨h, _, _, rfl⟩
    · exact EvE.cond_true (EvE.var h) (by simp [truthy]) rfl (EvE.var h2)
    · exact EvE.cond (bc := false) (EvE.var h) rfl
        (EvE.cast (EvE.const (.int IntTy.i32 0)) rfl)
  have haddr16 : EvE Gen.prog ⟨lc.upd 3 (.ptr nb 0),
      (m2.upd nb (bytes ++ [0])).upd ob B2, false⟩
      (.field (.field (.field (.var 0) 8) 0) 8) (.ptr ob (oo + 16)) := by
    have h := evField8Chain (rr := false) (o := 8) h0l hmB2 (by omega)
    simpa using h
  have hstoreLen := exsStoreU64At (lc := lc.upd 3 (.ptr nb 0))
    (m := (m2.upd nb (bytes ++ [0])).upd ob B2) (ro := false)
    (addrE := (.field (.field (.field (.var 0) 8) 0) 8))
    (valE := (.cond (.var 1) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))))
    haddr16 hcond3 rfl hmB2 (by have hq := hoo16; omega)
  -- the memory after the len store
  have hmB3 : (((m2.upd nb (bytes ++ [0])).upd ob B2).upd ob B3) ob = some B3 := by
    simp [Mem.upd, B3, hne_nb]
  have hret : ExS Gen.prog ⟨lc.upd 3 (.ptr nb 0),
      (((m2.upd nb (bytes ++ [0])).upd ob B2).upd ob (splice B2 (oo + 16) (encodeLE 8 len))), false⟩
      (.ret (some (.const (.int IntTy.i32 1))))
      (.ret (some (.int IntTy.i32 1))) ⟨lc.upd 3 (.ptr nb 0),
      (((m2.upd nb (bytes ++ [0])).upd ob B2).upd ob (splice B2 (oo + 16) (encodeLE 8 len))),
      false⟩ :=
    ExS.ret (EvE.const _)
  -- assemble the body
  have hbody : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_value_init_string_n.body
      (.ret (some (.int IntTy.i32 1)))
      ⟨lc.upd 3 (.ptr nb 0), (m2.upd nb (bytes ++ [0])).upd ob B3, false⟩ := by
    rw [show Gen.tg3json_value_init_string_n.body =
      .seq (.call none 102 [(.var 0)])
        (.seq (.store (.int IntTy.u32) (.field (.var 0) 0)
          (.cast IntTy.u32 (.const (.int IntTy.i32 4))))
          (.seq (.call (some 3) 253 [(.cond (.var 1) (.var 1) (.const (.ptr 4096 5375))),
            (.cond (.var 1) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))])
            (.seq (.store .ptr (.field (.field (.field (.var 0) 8) 0) 0) (.var 3))
              (.seq (.ite (.un .lnot IntTy.i32 (.var 3))
                (.seq (.call none 102 [(.var 0)]) (.ret (some (.const (.int IntTy.i32 0))))) .skip)
                (.seq (.store (.int IntTy.u64) (.field (.field (.field (.var 0) 8) 0) 8)
                  (.cond (.var 1) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))))
                  (.ret (some (.const (.int IntTy.i32 1))))))))) from rfl]
    rw [Mem.upd_upd_same] at hstoreLen hret
    exact ExS.seq hInit (ExS.seq hty (ExS.seq hcall (ExS.seq hstorePtr
      (ExS.seq hskip (ExS.seq hstoreLen hret)))))
  refine ⟨lc.upd 3 (.ptr nb 0), hbody, ?_⟩
  -- ValAt
  have hmB3_ob : ((m2.upd nb (bytes ++ [0])).upd ob B3) ob = some B3 := by
    simp [Mem.upd, B3, hne_nb]
  have hf32B1 : Fld32 B1 oo 4 :=
    valInitBlock_ty_fld32 (blk := blk) (oo := oo) (code := 4) hoo (by decide)
  have hf32B2 : Fld32 B2 oo 4 := by
    apply Fld32.splice_other (blk := B1) (o := oo + 8)
      (bs := encodeLE 8 (ptrPack (.ptr nb 0))) hf32B1
    · rw [encodeLE_length, hlenB1]; omega
    · left; omega
  have hf32 : Fld32 B3 oo 4 := by
    dsimp only [B3]
    apply Fld32.splice_other (blk := B2) (o := oo + 16)
      (bs := encodeLE 8 len) hf32B2
    · rw [encodeLE_length, hlenB2]; omega
    · left; omega
  have hf8B2 : Fld B2 (oo + 8) (ptrPack (.ptr nb 0)) := by
    dsimp only [B2]
    apply Fld.splice_same
    · rw [hlenB1]; omega
    · exact ptrPack_lt2 hnb_lt (by decide)
  have hf8 : Fld B3 (oo + 8) (ptrPack (.ptr nb 0)) := by
    dsimp only [B3]
    apply Fld.splice_other (blk := B2) (o := oo + 16)
      (bs := encodeLE 8 len) hf8B2
    · rw [encodeLE_length, hlenB2]; omega
    · left; omega
  have hf16 : Fld B3 (oo + 16) len := by
    dsimp only [B3]
    apply Fld.splice_same
    · rw [hlenB2]; omega
    · omega
  have hrep : StrRepAt ((m2.upd nb (bytes ++ [0])).upd ob B3) (ptrPack (.ptr nb 0)) bytes [nb] := by
    apply StrRepAt.some
    · exact hnb_lt
    · exact fun h => absurd h (by simp [allocMetaBlockId]; omega)
    · -- the fresh block content survives the cell stores
      have h1 : ((m2.upd nb (bytes ++ [0])).upd ob B3) nb =
          (m2.upd nb (bytes ++ [0])) nb := by
        simp [Mem.upd, hnbne, B3, B2, B1, B0, valInitBlock]
      rw [h1]
      exact hmS_nb
    · simp [bytes]
    · exact take_length_succ bytes
  refine ValAt.string hmB3_ob (by exact hmeta) (by rw [hlenB3]; exact hoo) hf32 hf8 (by rw [hbytes_len]; exact hf16)
    hrep (by simp) (by simp [Mem.upd, hne_nb, B3, B2, B1, B0, valInitBlock])

/-- Failed string construction restores a null cell without allocating. -/
theorem value_init_string_n_fail (lc : Locals) (m m' : Mem) (ob oo sb so len : Nat)
    (blk : Block) (h0 : lc 0 = some (.ptr ob oo)) (h1 : lc 1 = some (.ptr sb so) ∨
      (lc 1 = some .null ∧ sb = 4096 ∧ so = 5375 ∧ len = 0))
    (h2 : lc 2 = some (.int IntTy.u64 len)) (hm : m ob = some blk)
    (hoo : oo + 24 ≤ blk.length) (hmeta : ob ≠ allocMetaBlockId)
    (hlt : len + 1 < 18446744073709551616)
    (halloc : allocStep (m.upd ob (splice (valInitBlock blk oo) oo (encodeLE 4 4)))
      (len + 1) = .ok (none, m')) :
    ∃ out, ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_value_init_string_n.body
      (.ret (some (.int IntTy.i32 0))) ⟨lc.upd 3 .null, out, false⟩ ∧
      ValAt out ob oo .null [] ∧ (∀ b, b ≠ ob → out b = m b) := by
  let B0 := valInitBlock blk oo
  let B1 := splice B0 oo (encodeLE 4 4)
  let B2 := splice B1 (oo + 8) (encodeLE 8 (ptrPack .null))
  have hl : B0.length = blk.length := valInitBlock_length blk oo hoo
  have hl1 : B1.length = blk.length := valInitBlock_ty_length hoo
  have hl2 : B2.length = blk.length := by
    unfold B2
    rw [splice_length _ _ _ (by rw [encodeLE_length, hl1]; omega), hl1]
  have hi := init_value_call lc m ob oo blk (.var 0) (EvE.var h0) hm hoo hmeta
  have ht := valInit_type_store lc (initValueMem m ob oo blk) ob oo B0 4
    (by decide) h0 (by simp [initValueMem_valInitBlock, B0, Mem.upd]) (by omega)
  rw [initValueMem_valInitBlock, Mem.upd_upd_same] at ht
  rw [initValueMem_valInitBlock] at hi
  obtain ⟨lf,hdup,_,heq⟩ := strndup_local_fail
    (frameLocals [0,1] [.ptr sb so,.int IntTy.u64 len]) _ m' len rfl hlt halloc
  rw [heq] at hdup
  have hs : EvE Gen.prog ⟨lc, m.upd ob B1, false⟩
      (.cond (.var 1) (.var 1) (.const (.ptr 4096 5375))) (.ptr sb so) := by
    rcases h1 with h | ⟨h, rfl, rfl, _⟩
    · exact EvE.cond_true (EvE.var h) (by simp [truthy]) rfl (EvE.var h)
    · exact EvE.cond (bc := false) (EvE.var h) rfl (EvE.const _)
  have hn : EvE Gen.prog ⟨lc, m.upd ob B1, false⟩
      (.cond (.var 1) (.var 2) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
      (.int IntTy.u64 len) := by
    rcases h1 with h | ⟨h, _, _, rfl⟩
    · exact EvE.cond_true (EvE.var h) (by simp [truthy]) rfl (EvE.var h2)
    · exact EvE.cond (bc := false) (EvE.var h) rfl
        (EvE.cast (EvE.const (.int IntTy.i32 0)) rfl)
  have hc := ExS.call_dst (d := 3) (f := 253) (fn := Gen.tg3json__strndup_local)
    (EvArgs.cons hs (EvArgs.cons hn EvArgs.nil)) rfl rfl hdup
  have h0' : (lc.upd 3 .null) 0 = some (.ptr ob oo) := by simp [Locals.upd,h0]
  have h3 : (lc.upd 3 .null) 3 = some .null := by simp [Locals.upd]
  have hm1 : (m.upd ob B1) ob = some B1 := by simp [Mem.upd]
  have ha := evField8Chain (rr := false) (o := 0) h0' hm1 (by omega)
  have hp := exsStorePtrAt ha (evVarAt h3) rfl hm1 (by omega)
  rw [Mem.upd_upd_same] at hp
  have hm2 : (m.upd ob B2) ob = some B2 := by simp [Mem.upd]
  have hr := init_value_call (lc.upd 3 .null) _ ob oo B2 (.var 0)
    (EvE.var h0') hm2 (by omega) hmeta
  refine ⟨_, ?_, init_value_ValAt_null hm2 (by omega) hmeta, ?_⟩
  · exact ExS.seq hi (ExS.seq ht (ExS.seq hc (ExS.seq hp (ExS.seq_ret
      (ExS.ite (bc := true) (evLnotNull (EvE.var h3)) (truthy_boolVal true)
        (ExS.seq hr (ExS.ret (EvE.const _))))))))
  · intro b hb
    simp [initValueMem_valInitBlock, Mem.upd, hb]

/-! ### `tg3json__reserve_bytes_parser`

The parser-side reserve: same reserve core, plus budget accounting through the
`tg3json__parser` struct (`memory_budget` at offset 32, `max_single_alloc` at
40, `allocated` at 56) and stores back through the `ptr` and `capacity` cells.
The theorem covers the grow path (`needed > *capacity`) with a non-null
parser; the `needed ≤ *capacity` early return leaves memory unchanged. -/

/-- Load a `u64` field at offset `po + o` through local 0 = `ptr pb po`. -/
theorem evLoadU64Field {lc : Locals} {m : Mem} {ro : Bool} {pb po o v : Nat}
    {pblk : Block}
    (h0 : lc 0 = some (.ptr pb po)) (hm : m pb = some pblk)
    (hf : Fld pblk (po + o) v) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.load (.int IntTy.u64) (.field (.var 0) o))
      (.int IntTy.u64 v) := by
  have hfe : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var 0) o) (.ptr pb (po + o)) :=
    evFieldShift (he := evVarAt h0) hm (by have := hf.1; omega)
  exact evLoadFld hfe hm hf

def rpLe : Expr :=
  .bin .le (some IntTy.u64) (.var 3) (.load (.int IntTy.u64) (.var 4))
def rpCall : Stmt := .call (some 7) 104 [(.load (.int IntTy.u64) (.var 4)), (.var 3)]
def rpCheck : Expr :=
  .land (.bin .ne (some IntTy.u64) (.var 2)
      (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
    (.bin .gt (some IntTy.u64) (.var 7)
      (.bin .div (some IntTy.u64)
        (.cast IntTy.u64 (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
        (.var 2)))
def rpLoadPtr : Stmt := .set 5 (.load .ptr (.var 1))
def rpSetOld : Stmt := .set 8 (.bin .mul (some IntTy.u64) (.var 2) (.load (.int IntTy.u64) (.var 4)))
def rpSetNew : Stmt := .set 9 (.bin .mul (some IntTy.u64) (.var 2) (.var 7))
def rpSetDelta : Stmt :=
  .set 10 (.cond (.bin .gt (some IntTy.u64) (.var 9) (.var 8))
    (.bin .sub (some IntTy.u64) (.var 9) (.var 8))
    (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
def rpMaxChk : Stmt :=
  .ite (.land (.load (.int IntTy.u64) (.field (.var 0) 40))
      (.bin .gt (some IntTy.u64) (.var 9)
        (.load (.int IntTy.u64) (.field (.var 0) 40))))
    (.ret (some (.const (.int IntTy.i32 0)))) .skip
def rpBudChk : Stmt :=
  .ite (.land (.land (.load (.int IntTy.u64) (.field (.var 0) 32))
        (.bin .gt (some IntTy.u64) (.var 10)
          (.cast IntTy.u64 (.const (.int IntTy.i32 0)))))
      (.lor (.bin .gt (some IntTy.u64) (.var 10)
          (.load (.int IntTy.u64) (.field (.var 0) 32)))
        (.bin .gt (some IntTy.u64)
          (.load (.int IntTy.u64) (.field (.var 0) 56))
          (.bin .sub (some IntTy.u64) (.load (.int IntTy.u64) (.field (.var 0) 32))
            (.var 10)))))
    (.ret (some (.const (.int IntTy.i32 0)))) .skip
def rpAlloc : Stmt := .alloc (some 6) (.var 9)
def rpNullChk : Stmt := .ite (.un .lnot IntTy.i32 (.var 6)) rbRet0 .skip
def rpCopy : Stmt :=
  .ite (.land (.var 5)
      (.bin .gt (some IntTy.u64) (.var 8)
        (.cast IntTy.u64 (.const (.int IntTy.i32 0)))))
    (.memcpy (.var 6) (.var 5) (.var 8)) .skip
def rpFree : Stmt := .ite (.var 5) (.freeAny (.var 5)) .skip
def rpAllocUpd : Stmt :=
  .ite (.land (.var 0)
      (.bin .gt (some IntTy.u64) (.var 9) (.var 8)))
    (.store (.int IntTy.u64) (.field (.var 0) 56)
      (.cast IntTy.u64
        (.bin .add (some IntTy.u64)
          (.cast IntTy.u64 (.load (.int IntTy.u64) (.field (.var 0) 56)))
          (.cast IntTy.u64 (.bin .sub (some IntTy.u64) (.var 9) (.var 8))))))
    .skip
def rpStorePtr : Stmt := .store .ptr (.var 1) (.var 6)
def rpStoreCap : Stmt := .store (.int IntTy.u64) (.var 4) (.var 7)

theorem reserve_parser_body_eq : Gen.tg3json__reserve_bytes_parser.body =
    .seq (.ite rpLe rbRet1 .skip)
      (.seq rpCall (.seq (.ite rpCheck rbRet0 .skip)
        (.seq rpLoadPtr (.seq rpSetOld (.seq rpSetNew
          (.seq (.ite (.var 0) (.seq rpSetDelta (.seq rpMaxChk rpBudChk)) .skip)
            (.seq rpAlloc (.seq rpNullChk (.seq rpCopy (.seq rpFree
              (.seq rpAllocUpd (.seq rpStorePtr (.seq rpStoreCap rbRet1))))))))))))) := rfl

/-- Replacing `n` bytes of `blk` at `o` with the bytes already there is `blk`. -/
theorem splice_take_drop_self (blk : Block) (o n : Nat) (h : o + n ≤ blk.length) :
    splice blk o ((blk.drop o).take n) = blk := by
  unfold splice
  have hlen : ((blk.drop o).take n).length = n := by
    rw [List.length_take, List.length_drop]; omega
  rw [hlen]
  have hd : blk.drop (o + n) = (blk.drop o).drop n :=
    (List.drop_drop (i := n) (j := o) (l := blk)).symm
  rw [hd, List.append_assoc, List.take_append_drop n (blk.drop o),
    List.take_append_drop o blk]

/-- The `max_single_alloc` guard evaluates to false when the limit is 0 or
    the new byte count does not exceed it. -/
theorem evMaxChkFalse {l : Locals} {m : Mem} {pb po es nc maxsingle : Nat}
    {pblk : Block}
    (h0 : l 0 = some (.ptr pb po)) (hmp : m pb = some pblk)
    (hmaxs : Fld pblk (po + 40) maxsingle)
    (h9 : l 9 = some (.int IntTy.u64 (es * nc)))
    (hmaxok : maxsingle = 0 ∨ es * nc ≤ maxsingle)
    (hnew64 : es * nc < 18446744073709551616) :
    EvE Gen.prog ⟨l, m, false⟩
      (.land (.load (.int IntTy.u64) (.field (.var 0) 40))
        (.bin .gt (some IntTy.u64) (.var 9)
          (.load (.int IntTy.u64) (.field (.var 0) 40))))
      (boolVal false) := by
  rcases hmaxok with hmaxz | hle
  · exact EvE.land_false (evLoadU64Field h0 hmp hmaxs) (by simp [truthy, hmaxz])
  · by_cases hz : maxsingle = 0
    · exact EvE.land_false (evLoadU64Field h0 hmp hmaxs) (by simp [truthy, hz])
    · have hgt : EvE Gen.prog ⟨l, m, false⟩
          (.bin .gt (some IntTy.u64) (.var 9)
            (.load (.int IntTy.u64) (.field (.var 0) 40))) (boolVal false) :=
        EvE.bin (evVarAt h9) (evLoadU64Field h0 hmp hmaxs)
          (by rw [evalBin_gt_u64 (es * nc) maxsingle hnew64 hmaxs.2.2,
            decide_eq_false (by omega)])
      exact EvE.land_true (evLoadU64Field h0 hmp hmaxs) (by simp [truthy, hz]) hgt
        (truthy_boolVal false)

/-- The `memory_budget` guard evaluates to false when the budget is 0, the
    growth delta is 0, or both the delta fits the budget and the allocated
    counter stays within `budget - delta`. -/
theorem evBudChkFalse {l : Locals} {m : Mem} {pb po es nc budget allocated cap : Nat}
    {pblk : Block}
    (h0 : l 0 = some (.ptr pb po)) (hmp : m pb = some pblk)
    (hbudg : Fld pblk (po + 32) budget)
    (hallocf : Fld pblk (po + 56) allocated)
    (h10 : l 10 = some (.int IntTy.u64 (es * nc - es * cap)))
    (hbudok : budget = 0 ∨ es * nc - es * cap = 0 ∨
      (es * nc - es * cap ≤ budget ∧ allocated ≤ budget - (es * nc - es * cap)))
    (hnew64 : es * nc < 18446744073709551616)
    (halloc64 : allocated < 18446744073709551616) :
    EvE Gen.prog ⟨l, m, false⟩
      (.land (.land (.load (.int IntTy.u64) (.field (.var 0) 32))
          (.bin .gt (some IntTy.u64) (.var 10)
            (.cast IntTy.u64 (.const (.int IntTy.i32 0)))))
        (.lor (.bin .gt (some IntTy.u64) (.var 10)
            (.load (.int IntTy.u64) (.field (.var 0) 32)))
          (.bin .gt (some IntTy.u64)
            (.load (.int IntTy.u64) (.field (.var 0) 56))
            (.bin .sub (some IntTy.u64) (.load (.int IntTy.u64) (.field (.var 0) 32))
              (.var 10)))))
      (boolVal false) := by
  have hloadBud : EvE Gen.prog ⟨l, m, false⟩
      (.load (.int IntTy.u64) (.field (.var 0) 32)) (.int IntTy.u64 budget) :=
    evLoadU64Field h0 hmp hbudg
  have hloadAlloc : EvE Gen.prog ⟨l, m, false⟩
      (.load (.int IntTy.u64) (.field (.var 0) 56)) (.int IntTy.u64 allocated) :=
    evLoadU64Field h0 hmp hallocf
  have hdlt64 : es * nc - es * cap < 18446744073709551616 := by omega
  rcases hbudok with hbudz | hdlt0 | ⟨hdle, halle⟩
  · have hinner : EvE Gen.prog ⟨l, m, false⟩
        (.land (.load (.int IntTy.u64) (.field (.var 0) 32))
          (.bin .gt (some IntTy.u64) (.var 10)
            (.cast IntTy.u64 (.const (.int IntTy.i32 0))))) (boolVal false) :=
      EvE.land_false hloadBud (by simp [truthy, hbudz])
    exact EvE.land_false hinner (truthy_boolVal false)
  · by_cases hbz : budget = 0
    · have hinner : EvE Gen.prog ⟨l, m, false⟩
          (.land (.load (.int IntTy.u64) (.field (.var 0) 32))
            (.bin .gt (some IntTy.u64) (.var 10)
              (.cast IntTy.u64 (.const (.int IntTy.i32 0))))) (boolVal false) :=
        EvE.land_false hloadBud (by simp [truthy, hbz])
      exact EvE.land_false hinner (truthy_boolVal false)
    · have hc : EvE Gen.prog ⟨l, m, false⟩
          (.bin .gt (some IntTy.u64) (.var 10)
            (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal false) :=
        EvE.bin (evVarAt h10) (evConstCastU64Zero (s := ⟨l, m, false⟩))
          (by rw [evalBin_gt_u64 (es * nc - es * cap) 0 hdlt64 (by decide),
            decide_eq_false (by omega)])
      have hinner : EvE Gen.prog ⟨l, m, false⟩
          (.land (.load (.int IntTy.u64) (.field (.var 0) 32))
            (.bin .gt (some IntTy.u64) (.var 10)
              (.cast IntTy.u64 (.const (.int IntTy.i32 0))))) (boolVal false) :=
        EvE.land_true hloadBud (by simp [truthy, hbz]) hc (truthy_boolVal false)
      exact EvE.land_false hinner (truthy_boolVal false)
  · by_cases hbz : budget = 0
    · have hinner : EvE Gen.prog ⟨l, m, false⟩
          (.land (.load (.int IntTy.u64) (.field (.var 0) 32))
            (.bin .gt (some IntTy.u64) (.var 10)
              (.cast IntTy.u64 (.const (.int IntTy.i32 0))))) (boolVal false) :=
        EvE.land_false hloadBud (by simp [truthy, hbz])
      exact EvE.land_false hinner (truthy_boolVal false)
    · have hne : budget ≠ 0 := hbz
      by_cases hd0 : es * nc - es * cap = 0
      · have hc : EvE Gen.prog ⟨l, m, false⟩
            (.bin .gt (some IntTy.u64) (.var 10)
              (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal false) :=
          EvE.bin (evVarAt h10) (evConstCastU64Zero (s := ⟨l, m, false⟩))
            (by rw [evalBin_gt_u64 (es * nc - es * cap) 0 hdlt64 (by decide),
              decide_eq_false (by omega)])
        have hinner : EvE Gen.prog ⟨l, m, false⟩
            (.land (.load (.int IntTy.u64) (.field (.var 0) 32))
              (.bin .gt (some IntTy.u64) (.var 10)
                (.cast IntTy.u64 (.const (.int IntTy.i32 0))))) (boolVal false) :=
          EvE.land_true hloadBud (by simp [truthy, hne]) hc (truthy_boolVal false)
        exact EvE.land_false hinner (truthy_boolVal false)
      · have hdltpos : es * nc - es * cap > 0 := by omega
        have hc : EvE Gen.prog ⟨l, m, false⟩
            (.bin .gt (some IntTy.u64) (.var 10)
              (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal true) :=
          EvE.bin (evVarAt h10) (evConstCastU64Zero (s := ⟨l, m, false⟩))
            (by rw [evalBin_gt_u64 (es * nc - es * cap) 0 hdlt64 (by decide),
              decide_eq_true hdltpos])
        have hinner : EvE Gen.prog ⟨l, m, false⟩
            (.land (.load (.int IntTy.u64) (.field (.var 0) 32))
              (.bin .gt (some IntTy.u64) (.var 10)
                (.cast IntTy.u64 (.const (.int IntTy.i32 0))))) (boolVal true) :=
          EvE.land_true hloadBud (by simp [truthy, hne]) hc (truthy_boolVal true)
        have hgt1 : EvE Gen.prog ⟨l, m, false⟩
            (.bin .gt (some IntTy.u64) (.var 10)
              (.load (.int IntTy.u64) (.field (.var 0) 32))) (boolVal false) :=
          EvE.bin (evVarAt h10) hloadBud
            (by rw [evalBin_gt_u64 (es * nc - es * cap) budget hdlt64 hbudg.2.2,
              decide_eq_false (by omega)])
        have hsub : EvE Gen.prog ⟨l, m, false⟩
            (.bin .sub (some IntTy.u64) (.load (.int IntTy.u64) (.field (.var 0) 32))
              (.var 10)) (.int IntTy.u64 (budget - (es * nc - es * cap))) :=
          EvE.bin hloadBud (evVarAt h10)
            (by rw [evalBin_sub_u64 budget (es * nc - es * cap) hbudg.2.2 hdlt64,
              if_pos hdle])
        have hgt2 : EvE Gen.prog ⟨l, m, false⟩
            (.bin .gt (some IntTy.u64)
              (.load (.int IntTy.u64) (.field (.var 0) 56))
              (.bin .sub (some IntTy.u64) (.load (.int IntTy.u64) (.field (.var 0) 32))
                (.var 10))) (boolVal false) :=
          EvE.bin hloadAlloc hsub
            (by rw [evalBin_gt_u64 allocated (budget - (es * nc - es * cap)) halloc64
              (by have := hbudg.2.2; omega),
              decide_eq_false (by omega)])
        have hlor : EvE Gen.prog ⟨l, m, false⟩
            (.lor (.bin .gt (some IntTy.u64) (.var 10)
                (.load (.int IntTy.u64) (.field (.var 0) 32)))
              (.bin .gt (some IntTy.u64)
                (.load (.int IntTy.u64) (.field (.var 0) 56))
                (.bin .sub (some IntTy.u64) (.load (.int IntTy.u64) (.field (.var 0) 32))
                  (.var 10)))) (boolVal false) :=
          EvE.lor_false hgt1 (truthy_boolVal false) hgt2 (truthy_boolVal false)
        exact EvE.land_true hinner (truthy_boolVal true) hlor (truthy_boolVal false)

/-- Refinement post-condition for the grow path of
    `tg3json__reserve_bytes_parser` (non-null parser): failure leaves memory
    unchanged; success allocates the new block, copies `old_bytes` from the old
    block, frees the old block, updates the `ptr` and `capacity` cells, and
    bumps the parser's `allocated` counter by `new_bytes - old_bytes`. -/
def ReserveParserPost (m m' : Mem) (pb po db do_ cb co : Nat)
    (pblk dblk cblk : Block) (oldptr : Val)
    (old_bytes new_bytes new_cap allocated : Nat) (res : Val) : Prop :=
  (res = .int IntTy.i32 0 ∧ m' = m) ∨
  ∃ nb newblk,
    res = .int IntTy.i32 1 ∧
    m nb = none ∧ nb < 4294967295 ∧ nb ≠ allocMetaBlockId ∧
    m' nb = some newblk ∧ newblk.length = new_bytes ∧
    (oldptr = .null → newblk = List.replicate new_bytes 0) ∧
    (∀ ob oblk, oldptr = .ptr ob 0 → m ob = some oblk → old_bytes ≤ oblk.length →
      m' ob = none ∧
      newblk = List.take old_bytes oblk ++ List.replicate (new_bytes - old_bytes) 0) ∧
    m' db = some (splice dblk do_ (encodeLE 8 (ptrPack (.ptr nb 0)))) ∧
    m' cb = some (splice cblk co (encodeLE 8 new_cap)) ∧
    m' pb = some (splice pblk (po + 56)
      (encodeLE 8 ((allocated + (new_bytes - old_bytes)) % 18446744073709551616))) ∧
    (∀ x, x ≠ pb → x ≠ db → x ≠ cb → x ∉ reserveOldIds oldptr → x ≠ nb →
      x ≠ allocMetaBlockId → m' x = m x)

/-- The `delta = new_bytes - old_bytes` computation of
    `tg3json__reserve_bytes_parser`. -/
theorem exs_rp_set_delta (l9 : Locals) (m : Mem) (es cap nc : Nat)
    (h9 : l9 9 = some (.int IntTy.u64 (es * nc)))
    (h8 : l9 8 = some (.int IntTy.u64 (es * cap)))
    (hnewlt : es * nc < 18446744073709551616)
    (holdmul : es * cap < 18446744073709551616)
    (holdb : es * cap ≤ es * nc) (hncgt : cap < nc) :
    ∃ l10 : Locals, ExS Gen.prog ⟨l9, m, false⟩ rpSetDelta .normal ⟨l10, m, false⟩ ∧
      l10 = l9.upd 10 (.int IntTy.u64 (es * nc - es * cap)) := by
  have hc : EvE Gen.prog ⟨l9, m, false⟩
      (.bin .gt (some IntTy.u64) (.var 9) (.var 8))
      (boolVal (decide (es * nc > es * cap))) :=
    EvE.bin (evVarAt h9) (evVarAt h8)
      (evalBin_gt_u64 (es * nc) (es * cap) hnewlt holdmul)
  by_cases hz : es = 0
  · have hdz : es * nc - es * cap = 0 := by rw [hz, Nat.zero_mul, Nat.zero_mul]
    have hvc : decide (es * nc > es * cap) = false := by
      rw [hz, Nat.zero_mul, Nat.zero_mul]; decide
    have hd : EvE Gen.prog ⟨l9, m, false⟩
        (.cond (.bin .gt (some IntTy.u64) (.var 9) (.var 8))
          (.bin .sub (some IntTy.u64) (.var 9) (.var 8))
          (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (.int IntTy.u64 0) :=
      EvE.cond_false hc (truthy_boolVal (decide (es * nc > es * cap))) hvc
        (evConstCastU64Zero (s := ⟨l9, m, false⟩))
    refine ⟨l9.upd 10 (.int IntTy.u64 0), ExS.set hd, ?_⟩
    · rw [hdz]
  · have hgt0 : es * nc > es * cap := by
      have h1 : es * cap < es * cap + es * (nc - cap) :=
        Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.pos_of_ne_zero hz) (by omega))
      have h2 : es * cap + es * (nc - cap) = es * nc := by
        rw [← Nat.mul_add]
        have h3 : cap + (nc - cap) = nc := by omega
        rw [h3]
      omega
    have hsub : EvE Gen.prog ⟨l9, m, false⟩
        (.bin .sub (some IntTy.u64) (.var 9) (.var 8))
        (.int IntTy.u64 (es * nc - es * cap)) :=
      EvE.bin (evVarAt h9) (evVarAt h8)
        (by rw [evalBin_sub_u64 (es * nc) (es * cap) hnewlt holdmul, if_pos holdb])
    exact ⟨l9.upd 10 (.int IntTy.u64 (es * nc - es * cap)),
      ExS.set (EvE.cond_true hc (truthy_boolVal (decide (es * nc > es * cap)))
        (decide_eq_true hgt0) hsub), rfl⟩

/-- The load/set/alloc/copy/free/account/store tail of
    `tg3json__reserve_bytes_parser`, assuming the budget guards pass. -/
theorem reserve_parser_tail_correct
    (l : Locals) (m : Mem)
    (pb po db do_ cb co es cap nc : Nat)
    (pblk dblk cblk : Block)
    (oldptr : Val) (allocated maxsingle budget : Nat)
    (h0 : l 0 = some (.ptr pb po))
    (h1 : l 1 = some (.ptr db do_))
    (h2 : l 2 = some (.int IntTy.u64 es))
    (h4 : l 4 = some (.ptr cb co))
    (h7 : l 7 = some (.int IntTy.u64 nc))
    (hmp : m pb = some pblk) (hmd : m db = some dblk) (hmc : m cb = some cblk)
    (hcells : db ≠ cb ∧ db ≠ pb ∧ cb ≠ pb)
    (hmeta : db ≠ allocMetaBlockId ∧ cb ≠ allocMetaBlockId ∧ pb ≠ allocMetaBlockId)
    (hlen : po + 64 ≤ pblk.length ∧ do_ + 8 ≤ dblk.length ∧ co + 8 ≤ cblk.length)
    (hbudg : Fld pblk (po + 32) budget)
    (hmaxs : Fld pblk (po + 40) maxsingle)
    (hallocf : Fld pblk (po + 56) allocated)
    (hcapf : Fld cblk co cap)
    (hptrf : Fld dblk do_ (ptrPack oldptr))
    (hes : es < 18446744073709551616)
    (hcap64 : cap < 18446744073709551616)
    (hnc64 : nc < 18446744073709551616)
    (holdmul : es * cap < 18446744073709551616)
    (hnewlt : es * nc < 18446744073709551616)
    (hncgt : cap < nc)
    (halloc64 : allocated < 18446744073709551616)
    (hold : oldptr = .null ∨ ∃ ob oblk, oldptr = .ptr ob 0 ∧ ob < 4294967295 ∧
      m ob = some oblk ∧ es * cap ≤ oblk.length ∧ db ≠ ob ∧ pb ≠ ob ∧ cb ≠ ob ∧
      ob ≠ allocMetaBlockId) :
    ∃ lc' res m',
      ExS Gen.prog ⟨l, m, false⟩
        (.seq rpLoadPtr (.seq rpSetOld (.seq rpSetNew
          (.seq (.ite (.var 0) (.seq rpSetDelta (.seq rpMaxChk rpBudChk)) .skip)
            (.seq rpAlloc (.seq rpNullChk (.seq rpCopy (.seq rpFree
              (.seq rpAllocUpd (.seq rpStorePtr (.seq rpStoreCap rbRet1)))))))))))
        (.ret (some res)) ⟨lc', m', false⟩ ∧
      lc' 7 = some (.int IntTy.u64 nc) ∧
      ReserveParserPost m m' pb po db do_ cb co pblk dblk cblk oldptr
        (es * cap) (es * nc) nc allocated res := by
  -- load *ptr into slot 5
  let l5 := l.upd 5 oldptr
  have hloadPtr : ExS Gen.prog ⟨l, m, false⟩ rpLoadPtr .normal ⟨l5, m, false⟩ := by
    rcases hold with hnull | ⟨ob, oblk, hptrval, hob, hm_ob, -, -, -, -, -⟩
    · subst hnull
      have hload := evLoadNullAt (rr := false)
        (e := (.var 1)) (b := db) (o := do_) (blk := dblk)
        (evVarAt (ro := false) h1) hmd hptrf
      exact ExS.set hload
    · subst hptrval
      have hload := evLoadPtrK (rr := false)
        (e := (.var 1)) (b := db) (o := do_) (blk := dblk)
        (pb := ob) (k := 0)
        (evVarAt (ro := false) h1) hmd hptrf hob (by decide)
      exact ExS.set hload
  -- old_bytes = es * *capacity
  have h4' : l5 4 = some (.ptr cb co) := by simp [l5, Locals.upd, h4]
  have h2' : l5 2 = some (.int IntTy.u64 es) := by simp [l5, Locals.upd, h2]
  have hcapld : EvE Gen.prog ⟨l5, m, false⟩ (.load (.int IntTy.u64) (.var 4))
      (.int IntTy.u64 cap) := evLoadFld (evVarAt h4') hmc hcapf
  let l8 := l5.upd 8 (.int IntTy.u64 (es * cap))
  have hsetOld : ExS Gen.prog ⟨l5, m, false⟩ rpSetOld .normal ⟨l8, m, false⟩ := by
    have hmul := EvE.bin (p := Gen.prog) (s := ⟨l5, m, false⟩)
      (evVarAt h2') hcapld (evalBin_mul_u64 es cap hes hcap64)
    have hmul' : EvE Gen.prog ⟨l5, m, false⟩
        (.bin .mul (some IntTy.u64) (.var 2) (.load (.int IntTy.u64) (.var 4)))
        (.int IntTy.u64 (es * cap)) := by
      simpa [Nat.mod_eq_of_lt holdmul] using hmul
    exact ExS.set hmul'
  -- new_bytes = es * new_cap
  have h7' : l8 7 = some (.int IntTy.u64 nc) := by simp [l8, l5, Locals.upd, h7]
  have h2'' : l8 2 = some (.int IntTy.u64 es) := by simp [l8, l5, Locals.upd, h2]
  let l9 := l8.upd 9 (.int IntTy.u64 (es * nc))
  have hsetNew : ExS Gen.prog ⟨l8, m, false⟩ rpSetNew .normal ⟨l9, m, false⟩ := by
    have hmul := EvE.bin (p := Gen.prog) (s := ⟨l8, m, false⟩)
      (evVarAt h2'') (evVarAt h7') (evalBin_mul_u64 es nc hes hnc64)
    have hmul' : EvE Gen.prog ⟨l8, m, false⟩
        (.bin .mul (some IntTy.u64) (.var 2) (.var 7))
        (.int IntTy.u64 (es * nc)) := by
      simpa [Nat.mod_eq_of_lt hnewlt] using hmul
    exact ExS.set hmul'
  have holdb : es * cap ≤ es * nc := Nat.mul_le_mul_left es (Nat.le_of_lt hncgt)
  have h9 : l9 9 = some (.int IntTy.u64 (es * nc)) := by
    simp [l9, l8, l5, Locals.upd]
  have h8' : l9 8 = some (.int IntTy.u64 (es * cap)) := by
    simp [l9, l8, l5, Locals.upd]
  have h0' : l9 0 = some (.ptr pb po) := by simp [l9, l8, l5, Locals.upd, h0]
  -- the parser block: delta, max_single check, budget check (all pass)
  let l10 := l9.upd 10 (.int IntTy.u64 (es * nc - es * cap))
  have h10 : l10 10 = some (.int IntTy.u64 (es * nc - es * cap)) := by
    simp [l10, Locals.upd]
  have h0'' : l10 0 = some (.ptr pb po) := by simp [l10, l9, l8, l5, Locals.upd, h0]
  have h9' : l10 9 = some (.int IntTy.u64 (es * nc)) := by
    simp [l10, l9, l8, l5, Locals.upd]
  have hv0 : EvE Gen.prog ⟨l9, m, false⟩ (.var 0) (.ptr pb po) := evVarAt h0'
  have hsetDelta : ExS Gen.prog ⟨l9, m, false⟩ rpSetDelta .normal ⟨l10, m, false⟩ := by
      have hc : EvE Gen.prog ⟨l9, m, false⟩
          (.bin .gt (some IntTy.u64) (.var 9) (.var 8))
          (boolVal (decide (es * nc > es * cap))) :=
        EvE.bin (evVarAt h9) (evVarAt h8')
          (evalBin_gt_u64 (es * nc) (es * cap) hnewlt holdmul)
      by_cases hz : es = 0
      · have hdz : es * nc - es * cap = 0 := by
          rw [hz, Nat.zero_mul, Nat.zero_mul]
        have hvc : decide (es * nc > es * cap) = false := by
          rw [hz, Nat.zero_mul, Nat.zero_mul]; decide
        have hd : EvE Gen.prog ⟨l9, m, false⟩
            (.cond (.bin .gt (some IntTy.u64) (.var 9) (.var 8))
              (.bin .sub (some IntTy.u64) (.var 9) (.var 8))
              (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (.int IntTy.u64 0) :=
          EvE.cond_false hc
            (truthy_boolVal (decide (es * nc > es * cap))) hvc
            (evConstCastU64Zero (s := ⟨l9, m, false⟩))
        rw [show l10 = l9.upd 10 (.int IntTy.u64 0) from by simp only [l10, hdz]]
        exact ExS.set hd
      · have hgt0 : es * nc > es * cap := by
          have h1 : es * cap < es * cap + es * (nc - cap) :=
            Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.pos_of_ne_zero hz) (by omega))
          have h2 : es * cap + es * (nc - cap) = es * nc := by
            rw [← Nat.mul_add]
            have h3 : cap + (nc - cap) = nc := by omega
            rw [h3]
          omega
        have hsub : EvE Gen.prog ⟨l9, m, false⟩
            (.bin .sub (some IntTy.u64) (.var 9) (.var 8))
            (.int IntTy.u64 (es * nc - es * cap)) :=
          EvE.bin (evVarAt h9) (evVarAt h8')
            (by rw [evalBin_sub_u64 (es * nc) (es * cap) hnewlt holdmul,
              if_pos holdb])
        exact ExS.set
          (EvE.cond_true hc (truthy_boolVal (decide (es * nc > es * cap)))
            (decide_eq_true hgt0) hsub)
  by_cases hmaxfail : maxsingle ≠ 0 ∧ es * nc > maxsingle
  · -- the max_single_alloc guard fires
    have hload1 : EvE Gen.prog ⟨l10, m, false⟩
        (.load (.int IntTy.u64) (.field (.var 0) 40)) (.int IntTy.u64 maxsingle) :=
      evLoadU64Field h0'' hmp hmaxs
    have hgt : EvE Gen.prog ⟨l10, m, false⟩
        (.bin .gt (some IntTy.u64) (.var 9)
          (.load (.int IntTy.u64) (.field (.var 0) 40))) (boolVal true) :=
      EvE.bin (evVarAt h9') hload1
        (by rw [evalBin_gt_u64 (es * nc) maxsingle hnewlt hmaxs.2.2,
          decide_eq_true hmaxfail.2])
    have hcond : EvE Gen.prog ⟨l10, m, false⟩
        (.land (.load (.int IntTy.u64) (.field (.var 0) 40))
          (.bin .gt (some IntTy.u64) (.var 9)
            (.load (.int IntTy.u64) (.field (.var 0) 40)))) (boolVal true) :=
      EvE.land_true hload1 (by simp [truthy, hmaxfail.1]) hgt (truthy_boolVal true)
    have hmaxRet : ExS Gen.prog ⟨l9, m, false⟩
        (.ite (.var 0) (.seq rpSetDelta (.seq rpMaxChk rpBudChk)) .skip)
        (.ret (some (.int IntTy.i32 0))) ⟨l10, m, false⟩ :=
      ExS.ite (bc := true) hv0 rfl
        (ExS.seq hsetDelta (ExS.seq_ret (ExS.ite (bc := true) hcond
          (truthy_boolVal true) (ExS.ret (EvE.const _)))))
    have hlc7 : l10 7 = some (.int IntTy.u64 nc) := by
      simp [l10, l9, l8, l5, Locals.upd, h7]
    refine ⟨l10, .int IntTy.i32 0, m, ?_, hlc7, Or.inl ⟨rfl, rfl⟩⟩
    exact ExS.seq hloadPtr (ExS.seq hsetOld (ExS.seq hsetNew (ExS.seq_ret hmaxRet)))
  · have hmaxok : maxsingle = 0 ∨ es * nc ≤ maxsingle := by
      by_cases hz2 : maxsingle = 0
      · exact Or.inl hz2
      · exact Or.inr (by omega)
    have hmaxSkip : ExS Gen.prog ⟨l10, m, false⟩ rpMaxChk .normal ⟨l10, m, false⟩ :=
      ExS.ite (bc := false)
        (evMaxChkFalse h0'' hmp hmaxs h9' hmaxok hnewlt)
        (truthy_boolVal false) ExS.skip
    by_cases hbudfail : budget ≠ 0 ∧ es * nc - es * cap ≠ 0 ∧
        (es * nc - es * cap > budget ∨ allocated > budget - (es * nc - es * cap))
    · -- the memory_budget guard fires
      have hloadBud : EvE Gen.prog ⟨l10, m, false⟩
          (.load (.int IntTy.u64) (.field (.var 0) 32)) (.int IntTy.u64 budget) :=
        evLoadU64Field h0'' hmp hbudg
      have hloadAlloc : EvE Gen.prog ⟨l10, m, false⟩
          (.load (.int IntTy.u64) (.field (.var 0) 56)) (.int IntTy.u64 allocated) :=
        evLoadU64Field h0'' hmp hallocf
      have hdlt64 : es * nc - es * cap < 18446744073709551616 := by omega
      have hc : EvE Gen.prog ⟨l10, m, false⟩
          (.bin .gt (some IntTy.u64) (.var 10)
            (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal true) :=
        EvE.bin (evVarAt h10) (evConstCastU64Zero (s := ⟨l10, m, false⟩))
          (by rw [evalBin_gt_u64 (es * nc - es * cap) 0 hdlt64 (by decide),
            decide_eq_true (by omega)])
      have hinner : EvE Gen.prog ⟨l10, m, false⟩
          (.land (.load (.int IntTy.u64) (.field (.var 0) 32))
            (.bin .gt (some IntTy.u64) (.var 10)
              (.cast IntTy.u64 (.const (.int IntTy.i32 0))))) (boolVal true) :=
        EvE.land_true hloadBud (by simp [truthy, hbudfail.1]) hc (truthy_boolVal true)
      have hlor : EvE Gen.prog ⟨l10, m, false⟩
          (.lor (.bin .gt (some IntTy.u64) (.var 10)
              (.load (.int IntTy.u64) (.field (.var 0) 32)))
            (.bin .gt (some IntTy.u64)
              (.load (.int IntTy.u64) (.field (.var 0) 56))
              (.bin .sub (some IntTy.u64) (.load (.int IntTy.u64) (.field (.var 0) 32))
                (.var 10)))) (boolVal true) := by
        by_cases hdle : es * nc - es * cap ≤ budget
        · have hgt1 : EvE Gen.prog ⟨l10, m, false⟩
              (.bin .gt (some IntTy.u64) (.var 10)
                (.load (.int IntTy.u64) (.field (.var 0) 32))) (boolVal false) :=
            EvE.bin (evVarAt h10) hloadBud
              (by rw [evalBin_gt_u64 (es * nc - es * cap) budget hdlt64 hbudg.2.2,
                decide_eq_false (by omega)])
          have hsub : EvE Gen.prog ⟨l10, m, false⟩
              (.bin .sub (some IntTy.u64) (.load (.int IntTy.u64) (.field (.var 0) 32))
                (.var 10)) (.int IntTy.u64 (budget - (es * nc - es * cap))) :=
            EvE.bin hloadBud (evVarAt h10)
              (by rw [evalBin_sub_u64 budget (es * nc - es * cap) hbudg.2.2 hdlt64,
                if_pos hdle])
          have hgt2 : EvE Gen.prog ⟨l10, m, false⟩
              (.bin .gt (some IntTy.u64)
                (.load (.int IntTy.u64) (.field (.var 0) 56))
                (.bin .sub (some IntTy.u64) (.load (.int IntTy.u64) (.field (.var 0) 32))
                  (.var 10))) (boolVal true) :=
            EvE.bin hloadAlloc hsub
              (by rw [evalBin_gt_u64 allocated (budget - (es * nc - es * cap)) halloc64
                (by have := hbudg.2.2; omega),
                decide_eq_true (by omega)])
          exact EvE.lor_bool hgt1 hgt2
        · exact EvE.lor_true
            (EvE.bin (evVarAt h10) hloadBud
              (by rw [evalBin_gt_u64 (es * nc - es * cap) budget hdlt64 hbudg.2.2,
                decide_eq_true (by omega)]))
            (truthy_boolVal true)
      have hbudIte : ExS Gen.prog ⟨l10, m, false⟩ rpBudChk
          (.ret (some (.int IntTy.i32 0))) ⟨l10, m, false⟩ :=
        ExS.ite (bc := true)
          (EvE.land_true hinner (truthy_boolVal true) hlor (truthy_boolVal true))
          (truthy_boolVal true) (ExS.ret (EvE.const _))
      have hbudRet : ExS Gen.prog ⟨l9, m, false⟩
          (.ite (.var 0) (.seq rpSetDelta (.seq rpMaxChk rpBudChk)) .skip)
          (.ret (some (.int IntTy.i32 0))) ⟨l10, m, false⟩ :=
        ExS.ite (bc := true) hv0 rfl
          (ExS.seq hsetDelta (ExS.seq hmaxSkip hbudIte))
      have hlc7 : l10 7 = some (.int IntTy.u64 nc) := by
        simp [l10, l9, l8, l5, Locals.upd, h7]
      refine ⟨l10, .int IntTy.i32 0, m, ?_, hlc7, Or.inl ⟨rfl, rfl⟩⟩
      exact ExS.seq hloadPtr (ExS.seq hsetOld (ExS.seq hsetNew (ExS.seq_ret hbudRet)))
    · have hbudok : budget = 0 ∨ es * nc - es * cap = 0 ∨
          (es * nc - es * cap ≤ budget ∧ allocated ≤ budget - (es * nc - es * cap)) := by
        by_cases hbz : budget = 0
        · exact Or.inl hbz
        · by_cases hdz : es * nc - es * cap = 0
          · exact Or.inr (Or.inl hdz)
          · exact Or.inr (Or.inr (by omega))
      have hbudSkip : ExS Gen.prog ⟨l10, m, false⟩ rpBudChk .normal ⟨l10, m, false⟩ :=
        ExS.ite (bc := false)
          (evBudChkFalse h0'' hmp hbudg hallocf h10 hbudok hnewlt halloc64)
          (truthy_boolVal false) ExS.skip
      have hiteP : ExS Gen.prog ⟨l9, m, false⟩
          (.ite (.var 0) (.seq rpSetDelta (.seq rpMaxChk rpBudChk)) .skip)
          .normal ⟨l10, m, false⟩ :=
        ExS.ite (bc := true) hv0 rfl (ExS.seq hsetDelta (ExS.seq hmaxSkip hbudSkip))
      -- allocation
      obtain ⟨p, hal⟩ : ∃ p, allocStep m (es * nc) = .ok p := by
        unfold allocStep
        cases hm : readAllocMeta m with
        | none => exact ⟨(none, m), by simp [hm]⟩
        | some q =>
          simp only [hm]
          by_cases hcond : es * nc > q.2 ∨ 4294967296 ≤ q.1 ∨
              q.1 = allocMetaBlockId ∨ stackBlockBase ≤ q.1 ∨ (m q.1).isSome = true
          · exact ⟨(none, m), by rw [if_pos hcond]⟩
          · exact ⟨_, by rw [if_neg hcond]⟩
      obtain ⟨oid, m1⟩ := p
      cases oid with
      | none =>
        have hallocEx : ExS Gen.prog ⟨l10, m, false⟩ rpAlloc .normal
            ⟨l10.upd 6 .null, m1, false⟩ := by
          have h := exs_alloc_dst (lc := l10) (m := m) (d := 6) (sizeE := (.var 9))
            (t := IntTy.u64) (n := es * nc) (oid := none) (m1 := m1) (evVarAt h9') hal
          simpa [rpAlloc] using h
        have hm1 : m1 = m := GlTF.C.Alloc.allocStep_failure hal
        have h6 : (l10.upd 6 .null) 6 = some .null := by simp [Locals.upd]
        have hnot : EvE Gen.prog ⟨l10.upd 6 .null, m1, false⟩
            (.un .lnot IntTy.i32 (.var 6)) (boolVal true) := evLnotNull (EvE.var h6)
        have hnull : ExS Gen.prog ⟨l10.upd 6 .null, m1, false⟩ rpNullChk
            (.ret (some (.int IntTy.i32 0))) ⟨l10.upd 6 .null, m1, false⟩ :=
          ExS.ite (bc := true) hnot (truthy_boolVal true) (ExS.ret (EvE.const _))
        have hlc7 : (l10.upd 6 .null) 7 = some (.int IntTy.u64 nc) := by
          simp [l10, l9, l8, l5, Locals.upd, h7]
        refine ⟨l10.upd 6 .null, .int IntTy.i32 0, m1, ?_, hlc7,
          Or.inl ⟨rfl, by rw [hm1]⟩⟩
        exact ExS.seq hloadPtr (ExS.seq hsetOld (ExS.seq hsetNew (ExS.seq hiteP
          (ExS.seq hallocEx (ExS.seq_ret hnull)))))
      | some nb =>
        obtain ⟨hfresh, hnb_lt, hm1_nb_rep⟩ := allocStep_success_block hal
        have hm1_nb : m1 nb = some (List.replicate (es * nc) 0) := by simpa using hm1_nb_rep
        have hdbne_nb : db ≠ nb := by
          intro heq; rw [heq, hfresh] at hmd; simp at hmd
        have hcbne_nb : cb ≠ nb := by
          intro heq; rw [heq, hfresh] at hmc; simp at hmc
        have hpbne_nb : pb ≠ nb := by
          intro heq; rw [heq, hfresh] at hmp; simp at hmp
        let l11 := l10.upd 6 (.ptr nb 0)
        have h6 : l11 6 = some (.ptr nb 0) := by simp [l11, Locals.upd]
        have hlc7 : l11 7 = some (.int IntTy.u64 nc) := by
          simp [l11, l10, l9, l8, l5, Locals.upd, h7]
        have hallocEx : ExS Gen.prog ⟨l10, m, false⟩ rpAlloc .normal ⟨l11, m1, false⟩ := by
          have h := exs_alloc_dst (lc := l10) (m := m) (d := 6) (sizeE := (.var 9))
            (t := IntTy.u64) (n := es * nc) (oid := some nb) (m1 := m1) (evVarAt h9') hal
          simpa [rpAlloc] using h
        have hnot : EvE Gen.prog ⟨l11, m1, false⟩
            (.un .lnot IntTy.i32 (.var 6)) (boolVal false) := evLnotPtr (evVarAt h6)
        have hnullSkip : ExS Gen.prog ⟨l11, m1, false⟩ rpNullChk .normal ⟨l11, m1, false⟩ :=
          ExS.ite (bc := false) hnot (truthy_boolVal false) ExS.skip
        have h4'' : l11 4 = some (.ptr cb co) := by
          simp [l11, l10, l9, l8, l5, Locals.upd, h4]
        have h1' : l11 1 = some (.ptr db do_) := by
          simp [l11, l10, l9, l8, l5, Locals.upd, h1]
        rcases hold with hnullold | ⟨ob, oblk, hob0, hob, hm_ob, hlen_ge, hdbne_ob,
          hpbne_ob, hcbne_ob, hob_meta⟩
        · -- old pointer is null: no copy, no free, no allocated bump beyond delta=0
          have h5' : l11 5 = some .null := by
            simp [l11, l10, l9, l8, l5, Locals.upd, hnullold]
          have hcopy : ExS Gen.prog ⟨l11, m1, false⟩ rpCopy .normal ⟨l11, m1, false⟩ := by
            have hv : EvE Gen.prog ⟨l11, m1, false⟩ (.var 5) .null := evVarAt h5'
            have hcond : EvE Gen.prog ⟨l11, m1, false⟩
                (.land (.var 5) (.bin .gt (some IntTy.u64) (.var 8)
                  (.cast IntTy.u64 (.const (.int IntTy.i32 0))))) (boolVal false) :=
              EvE.land_false hv (by simp [truthy])
            exact ExS.ite (bc := false) hcond (truthy_boolVal false) ExS.skip
          have hfree : ExS Gen.prog ⟨l11, m1, false⟩ rpFree .normal ⟨l11, m1, false⟩ := by
            have hv : EvE Gen.prog ⟨l11, m1, false⟩ (.var 5) .null := evVarAt h5'
            exact ExS.ite (bc := false) hv rfl ExS.skip
          -- allocated stays: m4 = m1
          have hm1_pb : m1 pb = some pblk := by
            rw [GlTF.C.Alloc.allocStep_success_other hal hmeta.2.2 hpbne_nb]
            exact hmp
          by_cases hz : es = 0
          · -- delta = 0 → guard false → skip
            have h9'' : l11 9 = some (.int IntTy.u64 (es * nc)) := by
              simp [l11, l10, l9, l8, l5, Locals.upd]
            have h8'' : l11 8 = some (.int IntTy.u64 (es * cap)) := by
              simp [l11, l10, l9, l8, l5, Locals.upd]
            have h0''' : l11 0 = some (.ptr pb po) := by
              simp [l11, l10, l9, l8, l5, Locals.upd, h0]
            have hz0 : es * nc = 0 ∧ es * cap = 0 := by
              exact ⟨by rw [hz]; exact Nat.zero_mul nc,
                by rw [hz]; exact Nat.zero_mul cap⟩
            have hgtF : EvE Gen.prog ⟨l11, m1, false⟩
                (.bin .gt (some IntTy.u64) (.var 9) (.var 8)) (boolVal false) :=
              EvE.bin (evVarAt h9'') (evVarAt h8'')
                (by rw [evalBin_gt_u64 (es * nc) (es * cap) hnewlt holdmul,
                  decide_eq_false (by omega)])
            have hv0 : EvE Gen.prog ⟨l11, m1, false⟩ (.var 0) (.ptr pb po) :=
              evVarAt h0'''
            have hupd : ExS Gen.prog ⟨l11, m1, false⟩ rpAllocUpd .normal ⟨l11, m1, false⟩ :=
              ExS.ite (bc := false) (EvE.land_true hv0 (by simp [truthy]) hgtF
                (truthy_boolVal false)) (truthy_boolVal false) ExS.skip
            have hmd1 : m1 db = some dblk := by
              rw [GlTF.C.Alloc.allocStep_success_other hal hmeta.1 hdbne_nb]
              exact hmd
            have hmc1 : m1 cb = some cblk := by
              rw [GlTF.C.Alloc.allocStep_success_other hal hmeta.2.1 hcbne_nb]
              exact hmc
            have hstorePtr := exsStorePtrAt (lc := l11) (m := m1) (ro := false)
              (addrE := (.var 1)) (valE := (.var 6))
              (evVarAt h1') (evVarAt h6) rfl hmd1 hlen.2.1
            have hstoreCap := exsStoreU64At (lc := l11)
              (m := m1.upd db (splice dblk do_ (encodeLE 8 (ptrPack (.ptr nb 0)))))
              (ro := false) (addrE := (.var 4)) (valE := (.var 7))
              (evVarAt h4'') (evVarAt h7') rfl
              (by simp [Mem.upd, Ne.symm hcells.1, hmc1])
              hlen.2.2
            refine ⟨l11, .int IntTy.i32 1,
              (m1.upd db (splice dblk do_ (encodeLE 8 (ptrPack (.ptr nb 0))))).upd cb
                (splice cblk co (encodeLE 8 nc)), ?_, hlc7, ?_⟩
            · exact ExS.seq hloadPtr (ExS.seq hsetOld (ExS.seq hsetNew (ExS.seq hiteP
                (ExS.seq hallocEx (ExS.seq hnullSkip (ExS.seq hcopy (ExS.seq hfree
                  (ExS.seq hupd (ExS.seq hstorePtr (ExS.seq hstoreCap
                    (ExS.ret (EvE.const _))))))))))))
            · refine Or.inr ⟨nb, List.replicate (es * nc) 0, rfl, hfresh, hnb_lt, ?_,
                ?_, by simp, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
              · simp [allocMetaBlockId]; omega
              · simp [Mem.upd, Ne.symm hcbne_nb, Ne.symm hdbne_nb, hm1_nb]
              · intro ob' oblk' heq
                rw [hnullold] at heq
                simp at heq
              · show ((m1.upd db (splice dblk do_ (encodeLE 8 (ptrPack (.ptr nb 0))))).upd cb
                  (splice cblk co (encodeLE 8 nc))) db = _
                simp only [Mem.upd, if_neg hcells.1]
                simp
              · show ((m1.upd db (splice dblk do_ (encodeLE 8 (ptrPack (.ptr nb 0))))).upd cb
                  (splice cblk co (encodeLE 8 nc))) cb = _
                simp only [Mem.upd]
                simp
              · -- m' pb: unchanged (the delta is 0, so the counter store is skipped)
                have hpbne_cb : pb ≠ cb := Ne.symm hcells.2.2
                have hpbne_db : pb ≠ db := Ne.symm hcells.2.1
                have henc : encodeLE 8
                    ((allocated + (es * nc - es * cap)) % 18446744073709551616)
                    = (pblk.drop (po + 56)).take 8 := by
                  rw [hz0.1, hz0.2]
                  simp only [Nat.sub_zero, Nat.add_zero, Nat.mod_eq_of_lt halloc64]
                  exact hallocf.2.1.symm
                show ((m1.upd db (splice dblk do_ (encodeLE 8 (ptrPack (.ptr nb 0))))).upd cb
                  (splice cblk co (encodeLE 8 nc))) pb = _
                simp only [Mem.upd, if_neg hpbne_cb, if_neg hpbne_db]
                rw [hm1_pb, henc, splice_take_drop_self pblk (po + 56) 8 (by omega)]
              · intro x hxpb hxdb hxcb hxob hxnb hxm
                have h1 := GlTF.C.Alloc.allocStep_success_other hal hxm hxnb
                have e1 : ((m1.upd db (splice dblk do_ (encodeLE 8 (ptrPack (.ptr nb 0))))).upd cb
                    (splice cblk co (encodeLE 8 nc))) x = m1 x := by
                  simp only [Mem.upd, if_neg hxcb, if_neg hxdb]
                rw [e1, h1]
          · -- es ≠ 0 → delta > 0 → allocated bumped
            have h9'' : l11 9 = some (.int IntTy.u64 (es * nc)) := by
              simp [l11, l10, l9, l8, l5, Locals.upd]
            have h8'' : l11 8 = some (.int IntTy.u64 (es * cap)) := by
              simp [l11, l10, l9, l8, l5, Locals.upd]
            have h0''' : l11 0 = some (.ptr pb po) := by
              simp [l11, l10, l9, l8, l5, Locals.upd, h0]
            have hz' : es ≠ 0 := hz
            have hgtT : EvE Gen.prog ⟨l11, m1, false⟩
                (.bin .gt (some IntTy.u64) (.var 9) (.var 8)) (boolVal true) := by
              have hgt0 : es * nc > es * cap := by
                have h1 : es * cap < es * cap + es * (nc - cap) :=
                  Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.pos_of_ne_zero hz') (by omega))
                have h2 : es * cap + es * (nc - cap) = es * nc := by
                  rw [← Nat.mul_add]
                  have h3 : cap + (nc - cap) = nc := by omega
                  rw [h3]
                omega
              exact EvE.bin (evVarAt h9'') (evVarAt h8'')
                (by rw [evalBin_gt_u64 (es * nc) (es * cap) hnewlt holdmul,
                  decide_eq_true hgt0])
            have hm1_pb : m1 pb = some pblk := by
              rw [GlTF.C.Alloc.allocStep_success_other hal hmeta.2.2 hpbne_nb]
              exact hmp
            have haddr : EvE Gen.prog ⟨l11, m1, false⟩ (.field (.var 0) 56)
                (.ptr pb (po + 56)) :=
              evFieldShift (he := evVarAt h0''') hm1_pb (by have := hlen.1; omega)
            have hload : EvE Gen.prog ⟨l11, m1, false⟩
                (.load (.int IntTy.u64) (.field (.var 0) 56)) (.int IntTy.u64 allocated) :=
              evLoadFld haddr hm1_pb hallocf
            have hsub : EvE Gen.prog ⟨l11, m1, false⟩
                (.cast IntTy.u64 (.bin .sub (some IntTy.u64) (.var 9) (.var 8)))
                (.int IntTy.u64 ((es * nc - es * cap) % 18446744073709551616)) :=
              EvE.cast (EvE.bin (evVarAt h9'') (evVarAt h8'')
                (by rw [evalBin_sub_u64 (es * nc) (es * cap) hnewlt holdmul,
                  if_pos holdb]))
                (evalCast_u64_u64 (es * nc - es * cap))
            have hc1 : EvE Gen.prog ⟨l11, m1, false⟩
                (.cast IntTy.u64 (.load (.int IntTy.u64) (.field (.var 0) 56)))
                (.int IntTy.u64 (allocated % 18446744073709551616)) :=
              EvE.cast hload (evalCast_u64_u64 allocated)
            have hadd : EvE Gen.prog ⟨l11, m1, false⟩
                (.bin .add (some IntTy.u64)
                  (.cast IntTy.u64 (.load (.int IntTy.u64) (.field (.var 0) 56)))
                  (.cast IntTy.u64 (.bin .sub (some IntTy.u64) (.var 9) (.var 8))))
                (.int IntTy.u64 ((allocated % 18446744073709551616 +
                  (es * nc - es * cap) % 18446744073709551616) % 18446744073709551616)) :=
              EvE.bin hc1 hsub
                (evalBin_add_u64' (allocated % 18446744073709551616)
                  ((es * nc - es * cap) % 18446744073709551616) (by omega) (by omega))
            have hv' : EvE Gen.prog ⟨l11, m1, false⟩
                (.cast IntTy.u64 (.bin .add (some IntTy.u64)
                  (.cast IntTy.u64 (.load (.int IntTy.u64) (.field (.var 0) 56)))
                  (.cast IntTy.u64 (.bin .sub (some IntTy.u64) (.var 9) (.var 8)))))
                (.int IntTy.u64
                  ((allocated + (es * nc - es * cap)) % 18446744073709551616)) := by
              refine EvE.cast hadd ?_
              rw [evalCast_u64_u64]
              have h : ((allocated % 18446744073709551616 +
                  (es * nc - es * cap) % 18446744073709551616) % 18446744073709551616) %
                  18446744073709551616 =
                  (allocated + (es * nc - es * cap)) % 18446744073709551616 := by omega
              rw [h]
            have hupd : ExS Gen.prog ⟨l11, m1, false⟩ rpAllocUpd .normal
                ⟨l11, m1.upd pb (splice pblk (po + 56)
                  (encodeLE 8 ((allocated + (es * nc - es * cap)) % 18446744073709551616))),
                  false⟩ :=
              ExS.ite (bc := true)
                (EvE.land_true (evVarAt h0''') (by simp [truthy]) hgtT
                  (truthy_boolVal true))
                (truthy_boolVal true)
                (exsStoreU64At haddr hv' rfl hm1_pb (by have := hlen.1; omega))
            let m4 := m1.upd pb (splice pblk (po + 56)
              (encodeLE 8 ((allocated + (es * nc - es * cap)) % 18446744073709551616)))
            have hm4_pb : m4 pb = some (splice pblk (po + 56)
                (encodeLE 8 ((allocated + (es * nc - es * cap)) % 18446744073709551616))) := by
              simp [m4, Mem.upd]
            have hmd4 : m4 db = some dblk := by
              rw [show m4 db = m1 db from by simp [m4, Mem.upd, hcells.2.1]]
              rw [GlTF.C.Alloc.allocStep_success_other hal hmeta.1 hdbne_nb]
              exact hmd
            have hstorePtr := exsStorePtrAt (lc := l11) (m := m4) (ro := false)
              (addrE := (.var 1)) (valE := (.var 6))
              (evVarAt h1') (evVarAt h6) rfl hmd4 hlen.2.1
            have hmc4 : m4 cb = some cblk := by
              rw [show m4 cb = m1 cb from by simp [m4, Mem.upd, hcells.2.2]]
              rw [GlTF.C.Alloc.allocStep_success_other hal hmeta.2.1 hcbne_nb]
              exact hmc
            have hstoreCap := exsStoreU64At (lc := l11)
              (m := m4.upd db (splice dblk do_ (encodeLE 8 (ptrPack (.ptr nb 0)))))
              (ro := false) (addrE := (.var 4)) (valE := (.var 7))
              (evVarAt h4'') (evVarAt h7') rfl
              (by simp [Mem.upd, Ne.symm hcells.1, hmc4])
              hlen.2.2
            refine ⟨l11, .int IntTy.i32 1,
              (m4.upd db (splice dblk do_ (encodeLE 8 (ptrPack (.ptr nb 0))))).upd cb
                (splice cblk co (encodeLE 8 nc)), ?_, hlc7, ?_⟩
            · exact ExS.seq hloadPtr (ExS.seq hsetOld (ExS.seq hsetNew (ExS.seq hiteP
                (ExS.seq hallocEx (ExS.seq hnullSkip (ExS.seq hcopy (ExS.seq hfree
                  (ExS.seq hupd (ExS.seq hstorePtr (ExS.seq hstoreCap
                    (ExS.ret (EvE.const _))))))))))))
            · refine Or.inr ⟨nb, List.replicate (es * nc) 0, rfl, hfresh, hnb_lt, ?_,
                ?_, by simp, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
              · simp [allocMetaBlockId]; omega
              · simp [Mem.upd, m4, Ne.symm hcbne_nb, Ne.symm hdbne_nb,
                  Ne.symm hpbne_nb, hm1_nb]
              · intro ob' oblk' heq
                rw [hnullold] at heq
                simp at heq
              · show ((m4.upd db (splice dblk do_ (encodeLE 8 (ptrPack (.ptr nb 0))))).upd cb
                  (splice cblk co (encodeLE 8 nc))) db = _
                simp only [Mem.upd, if_neg hcells.1]
                simp
              · show ((m4.upd db (splice dblk do_ (encodeLE 8 (ptrPack (.ptr nb 0))))).upd cb
                  (splice cblk co (encodeLE 8 nc))) cb = _
                simp only [Mem.upd]
                simp
              · -- m' pb: the allocated counter was bumped
                show ((m4.upd db (splice dblk do_ (encodeLE 8 (ptrPack (.ptr nb 0))))).upd cb
                  (splice cblk co (encodeLE 8 nc))) pb = _
                simp only [Mem.upd, if_neg (Ne.symm hcells.2.2), if_neg (Ne.symm hcells.2.1)]
                exact hm4_pb
              · intro x hxpb hxdb hxcb hxob hxnb hxm
                have h1 := GlTF.C.Alloc.allocStep_success_other hal hxm hxnb
                have e1 : ((m4.upd db (splice dblk do_ (encodeLE 8 (ptrPack (.ptr nb 0))))).upd cb
                    (splice cblk co (encodeLE 8 nc))) x = m1 x := by
                  simp only [Mem.upd, m4, if_neg hxcb, if_neg hxdb, if_neg hxpb]
                rw [e1, h1]
        · -- old pointer is a live block
          have h5' : l11 5 = some (.ptr ob 0) := by
            simp [l11, l10, l9, l8, l5, Locals.upd, hob0]
          have hob_ne_nb : ob ≠ nb := by
            intro heq; rw [heq, hfresh] at hm_ob; simp at hm_ob
          have hm1_ob : m1 ob = some oblk := by
            rw [GlTF.C.Alloc.allocStep_success_other hal hob_meta hob_ne_nb]
            exact hm_ob
          have hm1_pb : m1 pb = some pblk := by
            rw [GlTF.C.Alloc.allocStep_success_other hal hmeta.2.2 hpbne_nb]
            exact hmp
          have hmd1 : m1 db = some dblk := by
            rw [GlTF.C.Alloc.allocStep_success_other hal hmeta.1 hdbne_nb]
            exact hmd
          have hmc1 : m1 cb = some cblk := by
            rw [GlTF.C.Alloc.allocStep_success_other hal hmeta.2.1 hcbne_nb]
            exact hmc
          have hbytes_len : (oblk.take (es * cap)).length = es * cap := by
            rw [List.length_take]; omega
          have holdb_le : es * cap ≤ es * nc := holdb
          -- copy
          by_cases hold0 : es * cap = 0
          · -- nothing to copy
            have hcopy : ExS Gen.prog ⟨l11, m1, false⟩ rpCopy .normal ⟨l11, m1, false⟩ := by
              have hv : EvE Gen.prog ⟨l11, m1, false⟩ (.var 5) (.ptr ob 0) := evVarAt h5'
              rw [hold0] at h8'
              have hgtF : EvE Gen.prog ⟨l11, m1, false⟩
                  (.bin .gt (some IntTy.u64) (.var 8)
                    (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal false) :=
                EvE.bin (evVarAt h8') (evConstCastU64Zero (s := ⟨l11, m1, false⟩))
                  (by rw [evalBin_gt_u64 0 0 (by omega) (by decide),
                    decide_eq_false (by decide)])
              exact ExS.ite (bc := false)
                (EvE.land_true hv (by simp [truthy]) hgtF (truthy_boolVal false))
                (truthy_boolVal false) ExS.skip
            have hfree : ExS Gen.prog ⟨l11, m1, false⟩ rpFree .normal
                ⟨l11, m1.erase ob, false⟩ := by
              have hv : EvE Gen.prog ⟨l11, m1, false⟩ (.var 5) (.ptr ob 0) := evVarAt h5'
              exact ExS.ite (bc := true) hv rfl
                (ExS.freeAny (p := Gen.prog) (s := ⟨l11, m1, false⟩) hv rfl hob_meta hm1_ob)
            -- allocated accounting (es may be 0 or not; same split as before)
            by_cases hz : es = 0
            · have h9'' : l11 9 = some (.int IntTy.u64 (es * nc)) := by
                simp [l11, l10, l9, l8, l5, Locals.upd]
              have h8'' : l11 8 = some (.int IntTy.u64 (es * cap)) := by
                simp [l11, l10, l9, l8, l5, Locals.upd]
              have h0''' : l11 0 = some (.ptr pb po) := by
                simp [l11, l10, l9, l8, l5, Locals.upd, h0]
              have hz0 : es * nc = 0 ∧ es * cap = 0 := by
                exact ⟨by rw [hz]; exact Nat.zero_mul nc,
                  by rw [hz]; exact Nat.zero_mul cap⟩
              have hgtF : EvE Gen.prog ⟨l11, m1.erase ob, false⟩
                  (.bin .gt (some IntTy.u64) (.var 9) (.var 8)) (boolVal false) :=
                EvE.bin (evVarAt h9'') (evVarAt h8'')
                  (by rw [evalBin_gt_u64 (es * nc) (es * cap) hnewlt holdmul,
                    decide_eq_false (by omega)])
              have hupd : ExS Gen.prog ⟨l11, m1.erase ob, false⟩ rpAllocUpd .normal
                  ⟨l11, m1.erase ob, false⟩ :=
                ExS.ite (bc := false)
                  (EvE.land_true (evVarAt h0''') (by simp [truthy]) hgtF
                    (truthy_boolVal false))
                  (truthy_boolVal false) ExS.skip
              have hm3_pb : m1.erase ob pb = some pblk := by
                simp [Mem.erase, hpbne_ob, hm1_pb]
              have hpb3 : (m1.erase ob) db = some dblk := by
                simp [Mem.erase, hdbne_ob, hmd1]
              have hcb3 : (m1.erase ob) cb = some cblk := by
                simp [Mem.erase, hcbne_ob, hmc1]
              have hstorePtr := exsStorePtrAt (lc := l11) (m := m1.erase ob) (ro := false)
                (addrE := (.var 1)) (valE := (.var 6))
                (evVarAt h1') (evVarAt h6) rfl hpb3 hlen.2.1
              have hstoreCap := exsStoreU64At (lc := l11)
                (m := (m1.erase ob).upd db (splice dblk do_ (encodeLE 8 (ptrPack (.ptr nb 0)))))
                (ro := false) (addrE := (.var 4)) (valE := (.var 7))
                (evVarAt h4'') (evVarAt h7') rfl
                (by simp [Mem.upd, Ne.symm hcells.1, hcb3])
                hlen.2.2
              let mfin := ((m1.erase ob).upd db (splice dblk do_ (encodeLE 8 (ptrPack (.ptr nb 0))))).upd cb
                (splice cblk co (encodeLE 8 nc))
              refine ⟨l11, .int IntTy.i32 1, mfin, ?_, hlc7, ?_⟩
              · exact ExS.seq hloadPtr (ExS.seq hsetOld (ExS.seq hsetNew (ExS.seq hiteP
                  (ExS.seq hallocEx (ExS.seq hnullSkip (ExS.seq hcopy (ExS.seq hfree
                    (ExS.seq hupd (ExS.seq hstorePtr (ExS.seq hstoreCap
                      (ExS.ret (EvE.const _))))))))))))
              · refine Or.inr ⟨nb, List.replicate (es * nc) 0, rfl, hfresh, hnb_lt, ?_,
                  ?_, by simp, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
                · simp [allocMetaBlockId]; omega
                · have e5 : mfin nb = some (List.replicate (es * nc) 0) := by
                    simp only [Mem.upd, mfin, if_neg (Ne.symm hcbne_nb),
                      if_neg (Ne.symm hdbne_nb), if_neg (Ne.symm hpbne_nb)]
                    simp only [Mem.erase, if_neg (Ne.symm hob_ne_nb)]
                    exact hm1_nb
                  rw [e5]
                · intro ob' oblk' heq hmob hle
                  have hobe : ob' = ob := by
                    rw [hob0] at heq
                    injection heq with hb hc
                    exact hb.symm
                  rw [hobe] at hmob ⊢
                  have hoblk : oblk' = oblk :=
                    Option.some.inj (hm_ob.symm.trans hmob).symm
                  refine ⟨?_, by rw [hoblk, hz0.2, hz0.1]; simp⟩
                  simp only [Mem.upd, mfin, if_neg (Ne.symm hcbne_ob),
                    if_neg (Ne.symm hdbne_ob), if_neg (Ne.symm hpbne_ob)]
                  simp [Mem.erase]
                · simp only [Mem.upd, mfin, if_neg hcells.1]
                  simp
                · simp only [Mem.upd, mfin]
                  simp
                · -- m' pb: allocated unchanged (delta = 0)
                  have henc : encodeLE 8
                      ((allocated + (es * nc - es * cap)) % 18446744073709551616)
                      = (pblk.drop (po + 56)).take 8 := by
                    rw [hz0.1, hz0.2]
                    simp only [Nat.sub_zero, Nat.add_zero, Nat.mod_eq_of_lt halloc64]
                    exact hallocf.2.1.symm
                  simp only [Mem.upd, mfin, if_neg (Ne.symm hcells.2.2),
                    if_neg (Ne.symm hcells.2.1)]
                  rw [hm3_pb, henc, splice_take_drop_self pblk (po + 56) 8 (by omega)]
                · intro x hxpb hxdb hxcb hxob hxnb hxm
                  have h1 := GlTF.C.Alloc.allocStep_success_other hal hxm hxnb
                  have hxneob : x ≠ ob := by
                    rw [hob0] at hxob
                    simp [reserveOldIds] at hxob
                    exact hxob
                  have e1 : mfin x = m1 x := by
                    simp only [Mem.upd, mfin, if_neg hxcb, if_neg hxdb, if_neg hxpb]
                    simp only [Mem.erase, if_neg hxneob]
                  rw [e1, h1]
            · -- es ≠ 0: delta = es * nc > 0, allocated bumped
              have hz' : es ≠ 0 := hz
              have h9'' : l11 9 = some (.int IntTy.u64 (es * nc)) := by
                simp [l11, l10, l9, l8, l5, Locals.upd]
              have h8'' : l11 8 = some (.int IntTy.u64 (es * cap)) := by
                simp [l11, l10, l9, l8, l5, Locals.upd]
              have h0''' : l11 0 = some (.ptr pb po) := by
                simp [l11, l10, l9, l8, l5, Locals.upd, h0]
              have hm3_pb : m1.erase ob pb = some pblk := by
                simp [Mem.erase, hpbne_ob, hm1_pb]
              have hgtT : EvE Gen.prog ⟨l11, m1.erase ob, false⟩
                  (.bin .gt (some IntTy.u64) (.var 9) (.var 8)) (boolVal true) := by
                have hgt0 : es * nc > es * cap := by
                  have h1 : es * cap < es * cap + es * (nc - cap) :=
                    Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.pos_of_ne_zero hz') (by omega))
                  have h2 : es * cap + es * (nc - cap) = es * nc := by
                    rw [← Nat.mul_add]
                    have h3 : cap + (nc - cap) = nc := by omega
                    rw [h3]
                  omega
                exact EvE.bin (evVarAt h9'') (evVarAt h8'')
                  (by rw [evalBin_gt_u64 (es * nc) (es * cap) hnewlt holdmul,
                    decide_eq_true hgt0])
              have haddr : EvE Gen.prog ⟨l11, m1.erase ob, false⟩ (.field (.var 0) 56)
                  (.ptr pb (po + 56)) :=
                evFieldShift (he := evVarAt h0''') hm3_pb (by have := hlen.1; omega)
              have hload : EvE Gen.prog ⟨l11, m1.erase ob, false⟩
                  (.load (.int IntTy.u64) (.field (.var 0) 56)) (.int IntTy.u64 allocated) :=
                evLoadFld haddr hm3_pb hallocf
              have hsub : EvE Gen.prog ⟨l11, m1.erase ob, false⟩
                  (.cast IntTy.u64 (.bin .sub (some IntTy.u64) (.var 9) (.var 8)))
                  (.int IntTy.u64 ((es * nc - es * cap) % 18446744073709551616)) :=
                EvE.cast (EvE.bin (evVarAt h9'') (evVarAt h8'')
                  (by rw [evalBin_sub_u64 (es * nc) (es * cap) hnewlt holdmul,
                    if_pos holdb]))
                  (evalCast_u64_u64 (es * nc - es * cap))
              have hc1 : EvE Gen.prog ⟨l11, m1.erase ob, false⟩
                  (.cast IntTy.u64 (.load (.int IntTy.u64) (.field (.var 0) 56)))
                  (.int IntTy.u64 (allocated % 18446744073709551616)) :=
                EvE.cast hload (evalCast_u64_u64 allocated)
              have hadd : EvE Gen.prog ⟨l11, m1.erase ob, false⟩
                  (.bin .add (some IntTy.u64)
                    (.cast IntTy.u64 (.load (.int IntTy.u64) (.field (.var 0) 56)))
                    (.cast IntTy.u64 (.bin .sub (some IntTy.u64) (.var 9) (.var 8))))
                  (.int IntTy.u64 ((allocated % 18446744073709551616 +
                    (es * nc - es * cap) % 18446744073709551616) % 18446744073709551616)) :=
                EvE.bin hc1 hsub
                  (evalBin_add_u64' (allocated % 18446744073709551616)
                    ((es * nc - es * cap) % 18446744073709551616) (by omega) (by omega))
              have hv' : EvE Gen.prog ⟨l11, m1.erase ob, false⟩
                  (.cast IntTy.u64 (.bin .add (some IntTy.u64)
                    (.cast IntTy.u64 (.load (.int IntTy.u64) (.field (.var 0) 56)))
                    (.cast IntTy.u64 (.bin .sub (some IntTy.u64) (.var 9) (.var 8)))))
                  (.int IntTy.u64
                    ((allocated + (es * nc - es * cap)) % 18446744073709551616)) := by
                refine EvE.cast hadd ?_
                rw [evalCast_u64_u64]
                have h : ((allocated % 18446744073709551616 +
                    (es * nc - es * cap) % 18446744073709551616) % 18446744073709551616) %
                    18446744073709551616 =
                    (allocated + (es * nc - es * cap)) % 18446744073709551616 := by omega
                rw [h]
              have hupd : ExS Gen.prog ⟨l11, m1.erase ob, false⟩ rpAllocUpd .normal
                  ⟨l11, (m1.erase ob).upd pb (splice pblk (po + 56)
                    (encodeLE 8 ((allocated + (es * nc - es * cap)) % 18446744073709551616))),
                    false⟩ :=
                ExS.ite (bc := true)
                  (EvE.land_true (evVarAt h0''') (by simp [truthy]) hgtT
                    (truthy_boolVal true))
                  (truthy_boolVal true)
                  (exsStoreU64At haddr hv' rfl hm3_pb (by have := hlen.1; omega))
              have hpb3 : (m1.erase ob) db = some dblk := by
                simp [Mem.erase, hdbne_ob, hmd1]
              have hcb3 : (m1.erase ob) cb = some cblk := by
                simp [Mem.erase, hcbne_ob, hmc1]
              have hstorePtr := exsStorePtrAt (lc := l11)
                (m := (m1.erase ob).upd pb (splice pblk (po + 56)
                  (encodeLE 8 ((allocated + (es * nc - es * cap)) % 18446744073709551616))))
                (ro := false) (addrE := (.var 1)) (valE := (.var 6))
                (evVarAt h1') (evVarAt h6) rfl
                (by simp [Mem.upd, hcells.2.1, hpb3]) hlen.2.1
              have hstoreCap := exsStoreU64At (lc := l11)
                (m := ((m1.erase ob).upd pb (splice pblk (po + 56)
                  (encodeLE 8 ((allocated + (es * nc - es * cap)) % 18446744073709551616)))).upd db
                  (splice dblk do_ (encodeLE 8 (ptrPack (.ptr nb 0)))))
                (ro := false) (addrE := (.var 4)) (valE := (.var 7))
                (evVarAt h4'') (evVarAt h7') rfl
                (by simp [Mem.upd, Ne.symm hcells.1, hcells.2.2, hcbne_ob, hcb3])
                hlen.2.2
              let mfin := (((m1.erase ob).upd pb (splice pblk (po + 56)
                  (encodeLE 8 ((allocated + (es * nc - es * cap)) % 18446744073709551616)))).upd db
                (splice dblk do_ (encodeLE 8 (ptrPack (.ptr nb 0))))).upd cb
                (splice cblk co (encodeLE 8 nc))
              refine ⟨l11, .int IntTy.i32 1, mfin, ?_, hlc7, ?_⟩
              · exact ExS.seq hloadPtr (ExS.seq hsetOld (ExS.seq hsetNew (ExS.seq hiteP
                  (ExS.seq hallocEx (ExS.seq hnullSkip (ExS.seq hcopy (ExS.seq hfree
                    (ExS.seq hupd (ExS.seq hstorePtr (ExS.seq hstoreCap
                      (ExS.ret (EvE.const _))))))))))))
              · refine Or.inr ⟨nb, List.replicate (es * nc) 0, rfl, hfresh, hnb_lt, ?_,
                  ?_, by simp, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
                · simp [allocMetaBlockId]; omega
                · have e5 : mfin nb = some (List.replicate (es * nc) 0) := by
                    simp only [Mem.upd, mfin, if_neg (Ne.symm hcbne_nb),
                      if_neg (Ne.symm hdbne_nb), if_neg (Ne.symm hpbne_nb)]
                    simp only [Mem.erase, if_neg (Ne.symm hob_ne_nb)]
                    exact hm1_nb
                  rw [e5]
                · intro ob' oblk' heq hmob hle
                  have hobe : ob' = ob := by
                    rw [hob0] at heq
                    injection heq with hb hc
                    exact hb.symm
                  rw [hobe] at hmob ⊢
                  have hoblk : oblk' = oblk :=
                    Option.some.inj (hm_ob.symm.trans hmob).symm
                  refine ⟨?_, by rw [hoblk, hold0]; simp⟩
                  simp only [Mem.upd, mfin, if_neg (Ne.symm hcbne_ob),
                    if_neg (Ne.symm hdbne_ob), if_neg (Ne.symm hpbne_ob)]
                  simp [Mem.erase]
                · simp only [Mem.upd, mfin, if_neg hcells.1]
                  simp
                · simp only [Mem.upd, mfin]
                  simp
                · -- m' pb: the counter was bumped
                  simp only [Mem.upd, mfin, if_neg (Ne.symm hcells.2.2),
                    if_neg (Ne.symm hcells.2.1), if_neg (Ne.symm hcells.1)]
                  simp [Mem.erase]
                · intro x hxpb hxdb hxcb hxob hxnb hxm
                  have h1 := GlTF.C.Alloc.allocStep_success_other hal hxm hxnb
                  have hxneob : x ≠ ob := by
                    rw [hob0] at hxob
                    simp [reserveOldIds] at hxob
                    exact hxob
                  have e1 : mfin x = m1 x := by
                    simp only [Mem.upd, mfin, if_neg hxcb, if_neg hxdb, if_neg hxpb]
                    simp only [Mem.erase, if_neg hxneob]
                  rw [e1, h1]
          · -- memcpy of old_bytes bytes (es * cap > 0, so es ≠ 0)
            have hz' : es ≠ 0 := by
              rintro rfl
              rw [Nat.zero_mul] at hold0
              omega
            have hm2_nb : m1.upd nb (oblk.take (es * cap)
                ++ List.replicate (es * nc - es * cap) 0) nb =
                some (oblk.take (es * cap) ++ List.replicate (es * nc - es * cap) 0) := by
              simp [Mem.upd]
            have h9'' : l11 9 = some (.int IntTy.u64 (es * nc)) := by
              simp [l11, l10, l9, l8, l5, Locals.upd]
            have h8'' : l11 8 = some (.int IntTy.u64 (es * cap)) := by
              simp [l11, l10, l9, l8, l5, Locals.upd]
            have h0''' : l11 0 = some (.ptr pb po) := by
              simp [l11, l10, l9, l8, l5, Locals.upd, h0]
            have hmem : memcpyMem m1 (.ptr nb 0) (.ptr ob 0) (es * cap) =
                .ok (m1.upd nb (splice (List.replicate (es * nc) 0) 0
                  (oblk.take (es * cap)))) := by
              unfold memcpyMem
              have hnotov : ¬ (nb = ob ∧ 0 < 0 + es * cap ∧ 0 < 0 + es * cap) := by
                rintro ⟨heq, _⟩; exact hob_ne_nb heq.symm
              simp only [hnotov, if_false]
              have hread : readBytes m1 ob 0 (es * cap) =
                  .ok (oblk.take (es * cap)) := by
                simp [readBytes, hm1_ob, hlen_ge]
              rw [hread]
              exact writeBytes_eq m1 nb 0 (List.replicate (es * nc) 0) hm1_nb
                (oblk.take (es * cap)) (by rw [List.length_replicate, hbytes_len]; omega)
            have hmcE := ExS.memcpy (p := Gen.prog) (s := ⟨l11, m1, false⟩)
              (evVarAt h6) (evVarAt h5') (evVarAt h8'') rfl hmem
            have hsp := splice_replicate_tail (oblk.take (es * cap)) (es * nc) (es * cap)
              hbytes_len (by omega)
            have hcopy : ExS Gen.prog ⟨l11, m1, false⟩ rpCopy .normal
                ⟨l11, m1.upd nb (oblk.take (es * cap)
                  ++ List.replicate (es * nc - es * cap) 0), false⟩ := by
              have hgtT : EvE Gen.prog ⟨l11, m1, false⟩
                  (.bin .gt (some IntTy.u64) (.var 8)
                    (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal true) :=
                EvE.bin (evVarAt h8'') (evConstCastU64Zero (s := ⟨l11, m1, false⟩))
                  (by rw [evalBin_gt_u64 (es * cap) 0 holdmul (by decide),
                    decide_eq_true (by omega)])
              exact ExS.ite (bc := true)
                (EvE.land_true (evVarAt h5') (by simp [truthy]) hgtT
                  (truthy_boolVal true))
                (truthy_boolVal true)
                (by simpa [hsp] using hmcE)
            let m2 := m1.upd nb (oblk.take (es * cap)
              ++ List.replicate (es * nc - es * cap) 0)
            have hm2_ob : m2 ob = some oblk := by
              rw [show m2 ob = m1 ob from by simp [m2, Mem.upd, hob_ne_nb]]
              exact hm1_ob
            have hfree : ExS Gen.prog ⟨l11, m2, false⟩ rpFree .normal
                ⟨l11, m2.erase ob, false⟩ := by
              have hv : EvE Gen.prog ⟨l11, m2, false⟩ (.var 5) (.ptr ob 0) := evVarAt h5'
              exact ExS.ite (bc := true) hv rfl
                (ExS.freeAny (p := Gen.prog) (s := ⟨l11, m2, false⟩) hv rfl hob_meta hm2_ob)
            -- allocated bumped (es ≠ 0)
            have hm3_pb : m2.erase ob pb = some pblk := by
              have h1 : m2.erase ob pb = m2 pb := by
                simp [Mem.erase, hpbne_ob]
              rw [h1]
              have h2 : m2 pb = m1 pb := by
                simp [m2, Mem.upd, hpbne_nb]
              rw [h2]
              rw [GlTF.C.Alloc.allocStep_success_other hal hmeta.2.2 hpbne_nb]
              exact hmp
            have hgtT : EvE Gen.prog ⟨l11, m2.erase ob, false⟩
                (.bin .gt (some IntTy.u64) (.var 9) (.var 8)) (boolVal true) := by
              have hgt0 : es * nc > es * cap := by
                have h1 : es * cap < es * cap + es * (nc - cap) :=
                  Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.pos_of_ne_zero hz') (by omega))
                have h2 : es * cap + es * (nc - cap) = es * nc := by
                  rw [← Nat.mul_add]
                  have h3 : cap + (nc - cap) = nc := by omega
                  rw [h3]
                omega
              exact EvE.bin (evVarAt h9'') (evVarAt h8'')
                (by rw [evalBin_gt_u64 (es * nc) (es * cap) hnewlt holdmul,
                  decide_eq_true hgt0])
            have haddr : EvE Gen.prog ⟨l11, m2.erase ob, false⟩ (.field (.var 0) 56)
                (.ptr pb (po + 56)) :=
              evFieldShift (he := evVarAt h0''') hm3_pb (by have := hlen.1; omega)
            have hload : EvE Gen.prog ⟨l11, m2.erase ob, false⟩
                (.load (.int IntTy.u64) (.field (.var 0) 56)) (.int IntTy.u64 allocated) :=
              evLoadFld haddr hm3_pb hallocf
            have hsub : EvE Gen.prog ⟨l11, m2.erase ob, false⟩
                (.cast IntTy.u64 (.bin .sub (some IntTy.u64) (.var 9) (.var 8)))
                (.int IntTy.u64 ((es * nc - es * cap) % 18446744073709551616)) :=
              EvE.cast (EvE.bin (evVarAt h9'') (evVarAt h8'')
                (by rw [evalBin_sub_u64 (es * nc) (es * cap) hnewlt holdmul,
                  if_pos holdb]))
                (evalCast_u64_u64 (es * nc - es * cap))
            have hc1 : EvE Gen.prog ⟨l11, m2.erase ob, false⟩
                (.cast IntTy.u64 (.load (.int IntTy.u64) (.field (.var 0) 56)))
                (.int IntTy.u64 (allocated % 18446744073709551616)) :=
              EvE.cast hload (evalCast_u64_u64 allocated)
            have hadd : EvE Gen.prog ⟨l11, m2.erase ob, false⟩
                (.bin .add (some IntTy.u64)
                  (.cast IntTy.u64 (.load (.int IntTy.u64) (.field (.var 0) 56)))
                  (.cast IntTy.u64 (.bin .sub (some IntTy.u64) (.var 9) (.var 8))))
                (.int IntTy.u64 ((allocated % 18446744073709551616 +
                  (es * nc - es * cap) % 18446744073709551616) % 18446744073709551616)) :=
              EvE.bin hc1 hsub
                (evalBin_add_u64' (allocated % 18446744073709551616)
                  ((es * nc - es * cap) % 18446744073709551616) (by omega) (by omega))
            have hv' : EvE Gen.prog ⟨l11, m2.erase ob, false⟩
                (.cast IntTy.u64 (.bin .add (some IntTy.u64)
                  (.cast IntTy.u64 (.load (.int IntTy.u64) (.field (.var 0) 56)))
                  (.cast IntTy.u64 (.bin .sub (some IntTy.u64) (.var 9) (.var 8)))))
                (.int IntTy.u64
                  ((allocated + (es * nc - es * cap)) % 18446744073709551616)) := by
              refine EvE.cast hadd ?_
              rw [evalCast_u64_u64]
              have h : ((allocated % 18446744073709551616 +
                  (es * nc - es * cap) % 18446744073709551616) % 18446744073709551616) %
                  18446744073709551616 =
                  (allocated + (es * nc - es * cap)) % 18446744073709551616 := by omega
              rw [h]
            have hupd : ExS Gen.prog ⟨l11, m2.erase ob, false⟩ rpAllocUpd .normal
                ⟨l11, (m2.erase ob).upd pb (splice pblk (po + 56)
                  (encodeLE 8 ((allocated + (es * nc - es * cap)) % 18446744073709551616))),
                  false⟩ :=
              ExS.ite (bc := true)
                (EvE.land_true (evVarAt h0''') (by simp [truthy]) hgtT
                  (truthy_boolVal true))
                (truthy_boolVal true)
                (exsStoreU64At haddr hv' rfl hm3_pb (by have := hlen.1; omega))
            have hpb3 : (m2.erase ob) db = some dblk := by
              have h1 : m2.erase ob db = m2 db := by simp [Mem.erase, hdbne_ob]
              rw [h1]
              have h2 : m2 db = m1 db := by simp [m2, Mem.upd, hdbne_nb]
              rw [h2]
              rw [GlTF.C.Alloc.allocStep_success_other hal hmeta.1 hdbne_nb]
              exact hmd
            have hcb3 : (m2.erase ob) cb = some cblk := by
              have h1 : m2.erase ob cb = m2 cb := by simp [Mem.erase, hcbne_ob]
              rw [h1]
              have h2 : m2 cb = m1 cb := by simp [m2, Mem.upd, hcbne_nb]
              rw [h2]
              rw [GlTF.C.Alloc.allocStep_success_other hal hmeta.2.1 hcbne_nb]
              exact hmc
            have hstorePtr := exsStorePtrAt (lc := l11)
              (m := (m2.erase ob).upd pb (splice pblk (po + 56)
                (encodeLE 8 ((allocated + (es * nc - es * cap)) % 18446744073709551616))))
              (ro := false) (addrE := (.var 1)) (valE := (.var 6))
              (evVarAt h1') (evVarAt h6) rfl
              (by simp [Mem.upd, hcells.2.1, hpb3]) hlen.2.1
            have hstoreCap := exsStoreU64At (lc := l11)
              (m := ((m2.erase ob).upd pb (splice pblk (po + 56)
                (encodeLE 8 ((allocated + (es * nc - es * cap)) % 18446744073709551616)))).upd db
                (splice dblk do_ (encodeLE 8 (ptrPack (.ptr nb 0)))))
              (ro := false) (addrE := (.var 4)) (valE := (.var 7))
              (evVarAt h4'') (evVarAt h7') rfl
              (by simp [Mem.upd, Ne.symm hcells.1, hcells.2.2, hcbne_ob, hcb3])
              hlen.2.2
            let mfin := (((m2.erase ob).upd pb (splice pblk (po + 56)
                (encodeLE 8 ((allocated + (es * nc - es * cap)) % 18446744073709551616)))).upd db
              (splice dblk do_ (encodeLE 8 (ptrPack (.ptr nb 0))))).upd cb
              (splice cblk co (encodeLE 8 nc))
            refine ⟨l11, .int IntTy.i32 1, mfin, ?_, hlc7, ?_⟩
            · exact ExS.seq hloadPtr (ExS.seq hsetOld (ExS.seq hsetNew (ExS.seq hiteP
                (ExS.seq hallocEx (ExS.seq hnullSkip (ExS.seq hcopy (ExS.seq hfree
                  (ExS.seq hupd (ExS.seq hstorePtr (ExS.seq hstoreCap
                    (ExS.ret (EvE.const _))))))))))))
            · refine Or.inr ⟨nb, oblk.take (es * cap) ++ List.replicate (es * nc - es * cap) 0,
                rfl, hfresh, hnb_lt, ?_, ?_, by rw [List.length_append, hbytes_len, List.length_replicate]; omega,
                fun h => absurd h (by rw [hob0] at h; simp at h), ?_, ?_, ?_, ?_, ?_⟩
              · simp [allocMetaBlockId]; omega
              · have e5 : mfin nb = some (oblk.take (es * cap)
                    ++ List.replicate (es * nc - es * cap) 0) := by
                  simp only [Mem.upd, mfin, if_neg (Ne.symm hcbne_nb),
                    if_neg (Ne.symm hdbne_nb), if_neg (Ne.symm hpbne_nb)]
                  simp only [Mem.erase, if_neg (Ne.symm hob_ne_nb)]
                  exact hm2_nb
                rw [e5]
              · intro ob' oblk' heq hmob hle
                have hobe : ob' = ob := by
                  rw [hob0] at heq
                  injection heq with hb hc
                  exact hb.symm
                rw [hobe] at hmob ⊢
                have hoblk : oblk' = oblk :=
                  Option.some.inj (hm_ob.symm.trans hmob).symm
                refine ⟨?_, by rw [hoblk]⟩
                simp only [Mem.upd, mfin, if_neg (Ne.symm hcbne_ob),
                  if_neg (Ne.symm hdbne_ob), if_neg (Ne.symm hpbne_ob)]
                simp [Mem.erase]
              · simp only [Mem.upd, mfin, if_neg hcells.1]
                simp
              · simp only [Mem.upd, mfin]
                simp
              · -- m' pb: the counter was bumped
                simp only [Mem.upd, mfin, if_neg (Ne.symm hcells.2.2),
                  if_neg (Ne.symm hcells.2.1), if_neg (Ne.symm hcells.1)]
                simp [Mem.erase]
              · intro x hxpb hxdb hxcb hxob hxnb hxm
                have h1 := GlTF.C.Alloc.allocStep_success_other hal hxm hxnb
                have hxneob : x ≠ ob := by
                  rw [hob0] at hxob
                  simp [reserveOldIds] at hxob
                  exact hxob
                have e1 : mfin x = m1 x := by
                  simp only [Mem.upd, mfin, if_neg hxcb, if_neg hxdb, if_neg hxpb]
                  simp only [Mem.erase, if_neg hxneob]
                  have h2 : m2 x = m1 x := by simp [m2, Mem.upd, hxnb]
                  exact h2
                rw [e1, h1]

/-- Full refinement of `tg3json__reserve_bytes_parser` on the grow path
    (`needed > *capacity`, non-null parser): the new capacity comes from
    `tg3json__grow_cap`, the overflow / max-single-alloc / budget guards either
    return 0 with memory unchanged or hand off to the tail. -/
theorem reserve_bytes_parser_correct
    (lc : Locals) (m : Mem)
    (pb po db do_ cb co es needed cap : Nat)
    (pblk dblk cblk : Block)
    (oldptr : Val) (allocated maxsingle budget : Nat)
    (h0 : lc 0 = some (.ptr pb po))
    (h1 : lc 1 = some (.ptr db do_))
    (h2 : lc 2 = some (.int IntTy.u64 es))
    (h3 : lc 3 = some (.int IntTy.u64 needed))
    (h4 : lc 4 = some (.ptr cb co))
    (hmp : m pb = some pblk) (hmd : m db = some dblk) (hmc : m cb = some cblk)
    (hcells : db ≠ cb ∧ db ≠ pb ∧ cb ≠ pb)
    (hmeta : db ≠ allocMetaBlockId ∧ cb ≠ allocMetaBlockId ∧ pb ≠ allocMetaBlockId)
    (hlen : po + 64 ≤ pblk.length ∧ do_ + 8 ≤ dblk.length ∧ co + 8 ≤ cblk.length)
    (hbudg : Fld pblk (po + 32) budget)
    (hmaxs : Fld pblk (po + 40) maxsingle)
    (hallocf : Fld pblk (po + 56) allocated)
    (hcapf : Fld cblk co cap)
    (hptrf : Fld dblk do_ (ptrPack oldptr))
    (hes : es < 18446744073709551616)
    (hneeded : needed < 18446744073709551616)
    (hcap64 : cap < 18446744073709551616)
    (holdmul : es * cap < 18446744073709551616)
    (halloc64 : allocated < 18446744073709551616)
    (hold : oldptr = .null ∨ ∃ ob oblk, oldptr = .ptr ob 0 ∧ ob < 4294967295 ∧
      m ob = some oblk ∧ es * cap ≤ oblk.length ∧ db ≠ ob ∧ pb ≠ ob ∧ cb ≠ ob ∧
      ob ≠ allocMetaBlockId)
    (hlt : needed > cap) :
    ∃ lc' res nc m',
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__reserve_bytes_parser.body
        (.ret (some res)) ⟨lc', m', false⟩ ∧
      lc' 7 = some (.int IntTy.u64 nc) ∧
      needed ≤ nc ∧ nc < 18446744073709551616 ∧ cap < nc ∧
      ReserveParserPost m m' pb po db do_ cb co pblk dblk cblk oldptr
        (es * cap) (es * nc) nc allocated res := by
  obtain ⟨nc, lg, hgx, -, hnc1, hnc2, hgt, -, -, -⟩ := grow_cap_correct
    (frameLocals [0, 1] [.int IntTy.u64 cap, .int IntTy.u64 needed]) m cap needed
    hcap64 hneeded rfl rfl
  have hncgt : cap < nc := hgt hlt
  have hcapld : EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.u64) (.var 4))
      (.int IntTy.u64 cap) := evLoadFld (evVarAt h4) hmc hcapf
  have hleSkip : ExS Gen.prog ⟨lc, m, false⟩ (.ite rpLe rbRet1 .skip) .normal
      ⟨lc, m, false⟩ :=
    ExS.ite (bc := false)
      (EvE.bin (evVarAt h3) hcapld
        (by rw [evalBin_le_u64 needed cap hneeded hcap64,
          decide_eq_false (by omega)]))
      (truthy_boolVal false) ExS.skip
  have hcall : ExS Gen.prog ⟨lc, m, false⟩ rpCall .normal
      ⟨lc.upd 7 (.int IntTy.u64 nc), m, false⟩ := by
    have hargs := EvArgs.cons hcapld (EvArgs.cons (evVarAt h3) EvArgs.nil)
    exact ExS.call_dst (d := 7) (f := 104) (fn := Gen.tg3json__grow_cap)
      hargs rfl rfl hgx
  let l7 := lc.upd 7 (.int IntTy.u64 nc)
  have h7 : l7 7 = some (.int IntTy.u64 nc) := by simp [l7, Locals.upd]
  have h3' : l7 3 = some (.int IntTy.u64 needed) := by simp [l7, Locals.upd, h3]
  have h2' : l7 2 = some (.int IntTy.u64 es) := by simp [l7, Locals.upd, h2]
  have h4' : l7 4 = some (.ptr cb co) := by simp [l7, Locals.upd, h4]
  have h1' : l7 1 = some (.ptr db do_) := by simp [l7, Locals.upd, h1]
  have h0' : l7 0 = some (.ptr pb po) := by simp [l7, Locals.upd, h0]
  by_cases hes0 : es = 0
  · subst hes0
    have hneF : EvE Gen.prog ⟨l7, m, false⟩
        (.bin .ne (some IntTy.u64) (.var 2)
          (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal false) :=
      EvE.bin (evVarAt h2') (evConstCastU64Zero (s := ⟨l7, m, false⟩))
        (evalBin_ne_u64 0 0 (by omega) (by decide))
    have hcheckSkip : ExS Gen.prog ⟨l7, m, false⟩ (.ite rpCheck rbRet0 .skip) .normal
        ⟨l7, m, false⟩ :=
      ExS.ite (bc := false) (EvE.land_false hneF (truthy_boolVal false))
        (truthy_boolVal false) ExS.skip
    have hnewlt : 0 * nc < 18446744073709551616 := by omega
    have holdb : 0 * cap ≤ 0 * nc := by omega
    obtain ⟨lc', res, m', htail, hlc7, hpost⟩ :=
      reserve_parser_tail_correct l7 m pb po db do_ cb co 0 cap nc pblk dblk cblk
        oldptr allocated maxsingle budget
        h0' h1' h2' h4' h7 hmp hmd hmc hcells hmeta hlen hbudg hmaxs hallocf hcapf
        hptrf (by omega) hcap64 hnc2 (by omega) (by omega) hncgt halloc64 hold
    refine ⟨lc', res, nc, m', ?_, hlc7, hnc1, hnc2, hncgt, hpost⟩
    rw [reserve_parser_body_eq]
    exact ExS.seq hleSkip (ExS.seq hcall (ExS.seq hcheckSkip htail))
  · have hes0' : es ≠ 0 := hes0
    have hlim64 : 18446744073709551615 / es < 18446744073709551616 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have hdiv : EvE Gen.prog ⟨l7, m, false⟩
        (.bin .div (some IntTy.u64)
          (.cast IntTy.u64 (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
          (.var 2)) (.int IntTy.u64 (18446744073709551615 / es)) := by
      have hneg := evNegOneU64 (s := ⟨l7, m, false⟩)
      exact EvE.bin hneg (evVarAt h2')
        (evalBin_div_u64 18446744073709551615 es (by omega) hes hes0')
    by_cases hbig : 18446744073709551615 / es < nc
    · -- the overflow guard fires
      have hneT : EvE Gen.prog ⟨l7, m, false⟩
          (.bin .ne (some IntTy.u64) (.var 2)
            (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal true) :=
        EvE.bin (evVarAt h2') (evConstCastU64Zero (s := ⟨l7, m, false⟩))
          (by rw [evalBin_ne_u64 es 0 hes (by decide), decide_eq_true hes0'])
      have hgtT : EvE Gen.prog ⟨l7, m, false⟩
          (.bin .gt (some IntTy.u64) (.var 7)
            (.bin .div (some IntTy.u64)
              (.cast IntTy.u64 (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
              (.var 2))) (boolVal true) :=
        EvE.bin (evVarAt h7) hdiv
          (by rw [evalBin_gt_u64 nc (18446744073709551615 / es) hnc2 hlim64,
            decide_eq_true hbig])
      have hcheckRet : ExS Gen.prog ⟨l7, m, false⟩ (.ite rpCheck rbRet0 .skip)
          (.ret (some (.int IntTy.i32 0))) ⟨l7, m, false⟩ :=
        ExS.ite (bc := true)
          (EvE.land_true hneT (truthy_boolVal true) hgtT (truthy_boolVal true))
          (truthy_boolVal true) (ExS.ret (EvE.const _))
      refine ⟨l7, .int IntTy.i32 0, nc, m, ?_, h7, hnc1, hnc2, hncgt,
        Or.inl ⟨rfl, rfl⟩⟩
      rw [reserve_parser_body_eq]
      exact ExS.seq hleSkip (ExS.seq hcall (ExS.seq_ret hcheckRet))
    · -- the overflow guard passes
      have hncle : nc ≤ 18446744073709551615 / es := Nat.le_of_not_gt hbig
      have hnewlt : es * nc < 18446744073709551616 := by
        have h1 : nc * es ≤ 18446744073709551615 / es * es :=
          Nat.mul_le_mul_right es hncle
        have h2 : nc * es ≤ 18446744073709551615 :=
          Nat.le_trans h1 (Nat.div_mul_le_self _ _)
        exact Nat.lt_succ_of_le (by rw [Nat.mul_comm]; exact h2)
      have hneT : EvE Gen.prog ⟨l7, m, false⟩
          (.bin .ne (some IntTy.u64) (.var 2)
            (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) (boolVal true) :=
        EvE.bin (evVarAt h2') (evConstCastU64Zero (s := ⟨l7, m, false⟩))
          (by rw [evalBin_ne_u64 es 0 hes (by decide), decide_eq_true hes0'])
      have hgtF : EvE Gen.prog ⟨l7, m, false⟩
          (.bin .gt (some IntTy.u64) (.var 7)
            (.bin .div (some IntTy.u64)
              (.cast IntTy.u64 (.un .neg IntTy.i32 (.const (.int IntTy.i32 1))))
              (.var 2))) (boolVal false) :=
        EvE.bin (evVarAt h7) hdiv
          (by rw [evalBin_gt_u64 nc (18446744073709551615 / es) hnc2 hlim64,
            decide_eq_false hbig])
      have hcheckSkip : ExS Gen.prog ⟨l7, m, false⟩ (.ite rpCheck rbRet0 .skip) .normal
          ⟨l7, m, false⟩ :=
        ExS.ite (bc := false)
          (EvE.land_true hneT (truthy_boolVal true) hgtF (truthy_boolVal false))
          (truthy_boolVal false) ExS.skip
      obtain ⟨lc', res, m', htail, hlc7, hpost⟩ :=
        reserve_parser_tail_correct l7 m pb po db do_ cb co es cap nc pblk dblk cblk
          oldptr allocated maxsingle budget
          h0' h1' h2' h4' h7 hmp hmd hmc hcells hmeta hlen hbudg hmaxs hallocf hcapf
          hptrf hes hcap64 hnc2 holdmul hnewlt hncgt halloc64 hold
      refine ⟨lc', res, nc, m', ?_, hlc7, hnc1, hnc2, hncgt, hpost⟩
      rw [reserve_parser_body_eq]
      exact ExS.seq hleSkip (ExS.seq hcall (ExS.seq hcheckSkip htail))

/-- The fast path only reads capacity, so the data and capacity fields can
    share a buffer block and the parser can be null. -/
theorem reserve_bytes_parser_no_grow
    (lc : Locals) (m : Mem) (cb co needed cap : Nat) (blk : Block)
    (h3 : lc 3 = some (.int IntTy.u64 needed))
    (h4 : lc 4 = some (.ptr cb co))
    (hm : m cb = some blk) (hf : Fld blk co cap)
    (hn : needed < 18446744073709551616)
    (hc : cap < 18446744073709551616) (hle : needed ≤ cap) :
    ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__reserve_bytes_parser.body
      (.ret (some (.int IntTy.i32 1))) ⟨lc, m, false⟩ := by
  have hld : EvE Gen.prog ⟨lc, m, false⟩ (.load (.int IntTy.u64) (.var 4))
      (.int IntTy.u64 cap) := evLoadFld (evVarAt h4) hm hf
  have hev : EvE Gen.prog ⟨lc, m, false⟩ rpLe (boolVal true) :=
    EvE.bin (evVarAt h3) hld
      (by rw [evalBin_le_u64 needed cap hn hc, decide_eq_true hle])
  rw [reserve_parser_body_eq]
  exact ExS.seq_ret (ExS.ite (bc := true) hev (truthy_boolVal true)
    (ExS.ret (EvE.const _)))

end GlTF.C.Proofs
