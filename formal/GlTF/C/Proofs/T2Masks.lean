/-
  T2 helper refinements: string equality, C-string equality and the string
  lemmas they need (`commonPrefix`, `memcmpAt`, `strlenAt`).
-/
import GlTF.C.Proofs.T2

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Glb

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

/-! ## `commonPrefix` properties -/

theorem commonPrefix_props (a b : Block) :
    ∀ (n oa ob k : Nat), commonPrefix a oa b ob n = k → k ≤ n →
      (∀ i < k, a[oa + i]? = b[ob + i]?) ∧
      (k < n → oa + k < a.length → ob + k < b.length → a[oa + k]? ≠ b[ob + k]?) := by
  intro n
  induction n with
  | zero =>
    intro oa ob k h hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨fun i hi => by omega, fun hh => by omega⟩
  | succ n ih =>
    intro oa ob k h hk
    rw [commonPrefix] at h
    split at h
    · rename_i x y hx hy
      by_cases hxy : x = y
      · simp only [hxy, ite_true] at h
        have hk'le : commonPrefix a (oa + 1) b (ob + 1) n ≤ n := by omega
        obtain ⟨hp, hd⟩ := ih (oa + 1) (ob + 1) _ rfl hk'le
        constructor
        · intro i hi
          cases i with
          | zero =>
            show a[oa]? = b[ob]?
            rw [hx, hy]; simp [hxy]
          | succ j =>
            have hij : oa + (j + 1) = (oa + 1) + j := by omega
            have hij' : ob + (j + 1) = (ob + 1) + j := by omega
            rw [hij, hij']; exact hp j (by omega)
        · intro hlt hba hbb
          have hcp : commonPrefix a (oa + 1) b (ob + 1) n < n := by omega
          have h1 := hd hcp (by omega) (by omega)
          have e1 : oa + k = (oa + 1) + commonPrefix a (oa + 1) b (ob + 1) n := by omega
          have e2 : ob + k = (ob + 1) + commonPrefix a (oa + 1) b (ob + 1) n := by omega
          rw [e1, e2]; exact h1
      · simp only [hxy, ite_false] at h
        have hk0 : k = 0 := by omega
        subst hk0
        constructor
        · intro i hi; omega
        · intro _ _ _
          show a[oa]? ≠ b[ob]?
          rw [hx, hy]
          intro hc
          exact hxy (Option.some.inj hc)
    · rename_i hnone
      have hk0 : k = 0 := by omega
      subst hk0
      constructor
      · intro i hi; omega
      · intro _ hba hbb
        exfalso
        -- a[oa]? and b[ob]? are both some, contradicting the match branch
        have hae : a[oa]? ≠ none := fun h => by
          have := List.getElem?_eq_none_iff.mp h; omega
        have hbe : b[ob]? ≠ none := fun h => by
          have := List.getElem?_eq_none_iff.mp h; omega
        cases ha : a[oa]? with
        | none => exact hae ha
        | some x =>
          cases hb : b[ob]? with
          | none => exact hbe hb
          | some y =>
            -- the split hypothesis excludes the some/some case
            exact hnone x y ha hb

theorem commonPrefix_le (a b : Block) :
    ∀ (n oa ob : Nat), commonPrefix a oa b ob n ≤ n := by
  intro n
  induction n with
  | zero => intro oa ob; simp [commonPrefix]
  | succ n ih =>
    intro oa ob
    rw [commonPrefix]
    split
    · rename_i x y _ _
      by_cases hxy : x = y
      · simp only [hxy, ite_true]; have := ih (oa + 1) (ob + 1); omega
      · simp only [hxy, ite_false]; omega
    · omega

theorem take_drop_getElem? (l : Block) (o n i : Nat) :
    ((l.drop o).take n)[i]? = if i < n then l[o + i]? else none := by
  rw [List.getElem?_take, List.getElem?_drop]

theorem commonPrefix_eq_len {a b : Block} {n oa ob : Nat}
    (hba : oa + n ≤ a.length) (hbb : ob + n ≤ b.length)
    (hk : commonPrefix a oa b ob n = n) :
    (a.drop oa).take n = (b.drop ob).take n := by
  apply List.ext_getElem?
  intro i
  rw [take_drop_getElem?, take_drop_getElem?]
  by_cases hi : i < n
  · simp only [hi, ite_true]
    exact (commonPrefix_props a b n oa ob n hk (Nat.le_refl n)).1 i hi
  · simp [hi]

theorem commonPrefix_eq_len_iff {a b : Block} {n oa ob : Nat}
    (hba : oa + n ≤ a.length) (hbb : ob + n ≤ b.length) :
    (commonPrefix a oa b ob n = n) ↔ ((a.drop oa).take n = (b.drop ob).take n) := by
  constructor
  · exact commonPrefix_eq_len hba hbb
  · intro heq
    have hle := commonPrefix_le a b n oa ob
    rcases Nat.lt_or_ge (commonPrefix a oa b ob n) n with hlt | hge
    · exfalso
      have hdiff := (commonPrefix_props a b n oa ob _ rfl (commonPrefix_le a b n oa ob)).2 hlt (by omega) (by omega)
      have h1 := congrArg (fun l => l[commonPrefix a oa b ob n]?) heq
      rw [take_drop_getElem?, take_drop_getElem?, if_pos hlt, if_pos hlt] at h1
      exact hdiff h1
    · omega

theorem wrap32_sub_ne_zero {x y : UInt8} (h : x ≠ y) :
    IntTy.wrap IntTy.i32 ((x.toNat : Int) - (y.toNat : Int)) ≠ 0 := by
  have hx : x.toNat < 256 := x.toNat_lt
  have hy : y.toNat < 256 := y.toNat_lt
  have hne : x.toNat ≠ y.toNat := fun hh => h (UInt8.toNat_inj.mp hh)
  have hz : (x.toNat : Int) - (y.toNat : Int) ≠ 0 := by omega
  simp only [IntTy.wrap, IntTy.i32, IntTy.modulus, Nat.reducePow]
  change (((x.toNat : Int) - (y.toNat : Int)) % (4294967296 : Int)).toNat ≠ 0
  by_cases hpos : (0 : Int) ≤ (x.toNat : Int) - (y.toNat : Int)
  · have h1 : ((x.toNat : Int) - (y.toNat : Int)) % (4294967296 : Int)
        = (x.toNat : Int) - (y.toNat : Int) := Int.emod_eq_of_lt hpos (by omega)
    rw [h1]
    intro hh
    rw [Int.toNat_eq_zero] at hh
    omega
  · have hmod : ((x.toNat : Int) - (y.toNat : Int)) % (4294967296 : Int)
        = ((x.toNat : Int) - (y.toNat : Int)) + 4294967296 := by
      have hh := Int.add_mul_emod_self_left ((x.toNat : Int) - (y.toNat : Int)) 4294967296 1
      have h2 : ((x.toNat : Int) - (y.toNat : Int)) + 4294967296 * 1
          = (x.toNat : Int) - (y.toNat : Int) + 4294967296 := by omega
      have h3 : (((x.toNat : Int) - (y.toNat : Int)) + 4294967296)
            % (4294967296 : Int) = ((x.toNat : Int) - (y.toNat : Int)) + 4294967296 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      omega
    rw [hmod]
    intro hh
    rw [Int.toNat_eq_zero] at hh
    omega

theorem memcmpAt_zero_iff {m : Mem} {ba bb oa ob n v : Nat} {a b : Block}
    (ha : m ba = some a) (hb : m bb = some b)
    (hna : oa + n ≤ a.length) (hnb : ob + n ≤ b.length)
    (h : memcmpAt m (.ptr ba oa) (.ptr bb ob) n = .ok (.int IntTy.i32 v)) :
    (v = 0) ↔ ((a.drop oa).take n = (b.drop ob).take n) := by
  rw [memcmpAt] at h
  simp only [ha, hb] at h
  rw [ite_eq_left ⟨hna, hnb⟩] at h
  let k := commonPrefix a oa b ob n
  have hkdef : commonPrefix a oa b ob n = k := rfl
  have hkle : k ≤ n := commonPrefix_le a b n oa ob
  by_cases hk : k < n
  · rw [dif_pos hk] at h
    have hka : a[oa + k]? = some a[oa + k] := List.getElem?_eq_getElem (by omega)
    have hkb : b[ob + k]? = some b[ob + k] := List.getElem?_eq_getElem (by omega)
    rw [hka, hkb] at h
    have hne : a[oa + k] ≠ b[ob + k] := by
      have hd := (commonPrefix_props a b n oa ob k hkdef hkle).2 hk (by omega) (by omega)
      simpa [hka, hkb] using hd
    have hv : v = IntTy.wrap IntTy.i32 ((a[oa + k].toNat : Int) - (b[ob + k].toNat : Int)) := by
      simp only [Res.ok.injEq, Val.int.injEq] at h
      exact h.2.symm
    constructor
    · intro hv0
      rw [hv] at hv0
      exact absurd hv0 (wrap32_sub_ne_zero hne)
    · intro heq
      have h1 := congrArg (fun l => l[k]?) heq
      rw [take_drop_getElem?, take_drop_getElem?, if_pos hk, if_pos hk] at h1
      rw [hka, hkb] at h1
      exact absurd (Option.some.inj h1) hne
  · have hkn : k = n := by omega
    rw [dif_neg hk] at h
    simp only [Res.ok.injEq, Val.int.injEq] at h
    have hv0 : v = 0 := h.2.symm
    have hkn' : commonPrefix a oa b ob n = n := by rw [hkdef]; exact hkn
    constructor
    · intro _; exact commonPrefix_eq_len hna hnb hkn'
    · intro _; exact hv0

/-! ## pointer pack/unpack and `tg3__str_eq` -/

theorem ptrUnpack_pack (b o : Nat) (hb : b < 4294967296) (ho : o < 4294967296) :
    ptrUnpack (ptrPack (.ptr b o)) = .ptr b o := by
  unfold ptrPack ptrUnpack
  have hv : 1 + b * 4294967296 + o ≠ 0 := by omega
  simp only [hv, ite_false]
  have he : 1 + b * 4294967296 + o - 1 = b * 4294967296 + o := by omega
  rw [he]
  have hd : (b * 4294967296 + o) / 4294967296 = b := by
    have h := Nat.add_mul_div_right o b (z := 4294967296) (by decide)
    have heq : o + b * 4294967296 = b * 4294967296 + o := Nat.add_comm _ _
    rw [← heq, h, Nat.div_eq_of_lt ho]; omega
  have hm : (b * 4294967296 + o) % 4294967296 = o := by
    have h := Nat.add_mul_mod_self_right o b 4294967296
    have heq : o + b * 4294967296 = b * 4294967296 + o := Nat.add_comm _ _
    rw [← heq, h, Nat.mod_eq_of_lt ho]
  rw [hd, hm]

theorem load_ptr_of_block (m : Mem) (b : Nat) (blk : Block) (o val : Nat)
    (hm : m b = some blk) (ho : o + 8 ≤ blk.length) (hval : val < 256 ^ 8)
    (he : List.take 8 (List.drop o blk) = encodeLE 8 val) :
    load m .ptr (.ptr b o) = .ok (ptrUnpack val) := by
  simp only [load, readBytes, hm, ho, ite_true, Res.bind_eq, Res.bind_ok, Ty.size]
  rw [he, decodeLE_encodeLE, Nat.mod_eq_of_lt hval]
  rfl

theorem evCastU32ToU64 (loc : Locals) (m : Mem) (ro : Bool) (n : Nat) (e : Expr)
    (hn : n < 4294967296) (h : EvE Gen.prog ⟨loc, m, ro⟩ e (.int IntTy.u32 n)) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.cast IntTy.u64 e) (.int IntTy.u64 n) := by
  refine EvE.cast h ?_
  simp [evalCast, IntTy.u64, IntTy.u32, IntTy.modulus,
    Nat.mod_eq_of_lt (by omega : n < 18446744073709551616)]

theorem evalBin_eq_i32_zero (n : Nat) (hn : n < 4294967296) :
    evalBin .eq (some IntTy.i32) (.int IntTy.i32 n) (.int IntTy.i32 0)
      = .ok (boolVal (n = 0)) := by
  rw [show evalBin .eq (some IntTy.i32) (.int IntTy.i32 n) (.int IntTy.i32 0)
      = .ok (boolVal (IntTy.toInt IntTy.i32 n = IntTy.toInt IntTy.i32 0)) from
      evalBin_eq_i32_gen n 0 hn (by decide)]
  have h0 : IntTy.toInt IntTy.i32 0 = 0 := toInt_i32_zero
  rw [h0]
  have hiff : (IntTy.toInt IntTy.i32 n = 0) ↔ n = 0 := by
    rw [toInt_i32_eq n hn]
    by_cases h : n < 2147483648 <;> simp [h] <;> omega
  simp only [hiff]

theorem wrap_lt (t : IntTy) (z : Int) : IntTy.wrap t z < t.modulus := by
  unfold IntTy.wrap
  have hpos : (0 : Int) < (t.modulus : Int) := by
    show (0 : Int) < ((2 ^ t.width : Nat) : Int)
    have : 0 < 2 ^ t.width := Nat.two_pow_pos t.width
    omega
  have h1 := Int.emod_nonneg z (by omega : (t.modulus : Int) ≠ 0)
  have h2 := Int.emod_lt_of_pos z hpos
  have h3 : (((z % (t.modulus : Int)).toNat : Int)) = z % (t.modulus : Int) :=
    Int.toNat_of_nonneg h1
  omega

theorem memcmpAt_result_lt {m : Mem} {ba bb oa ob n : Nat} {a b : Block}
    (ha : m ba = some a) (hb : m bb = some b)
    (hna : oa + n ≤ a.length) (hnb : ob + n ≤ b.length) :
    ∃ v, memcmpAt m (.ptr ba oa) (.ptr bb ob) n = .ok (.int IntTy.i32 v) ∧ v < 4294967296 := by
  rw [memcmpAt]
  simp only [ha, hb]
  rw [ite_eq_left ⟨hna, hnb⟩]
  by_cases hk : commonPrefix a oa b ob n < n
  · rw [dif_pos hk]
    have hka : a[oa + commonPrefix a oa b ob n]? = some a[oa + commonPrefix a oa b ob n] :=
      List.getElem?_eq_getElem (by omega)
    have hkb : b[ob + commonPrefix a oa b ob n]? = some b[ob + commonPrefix a oa b ob n] :=
      List.getElem?_eq_getElem (by omega)
    rw [hka, hkb]
    exact ⟨_, rfl, wrap_lt _ _⟩
  · rw [dif_neg hk]
    exact ⟨0, rfl, by decide⟩

def strEqCmpExpr : Expr :=
  .cond (.bin .eq (some IntTy.i32)
      (.memcmp (.load .ptr (.field (.var 0) 0))
        (.load .ptr (.field (.var 1) 0))
        (.cast IntTy.u64 (.load (Ty.int IntTy.u32) (.field (.var 0) 8))))
      (.const (.int IntTy.i32 0)))
    (.const (.int IntTy.i32 1))
    (.const (.int IntTy.i32 0))

/-- Where an array lives: a block and the offset of its first element. An empty
array may use any live block, since its pointer field is never followed. -/
structure Loc where
  b : Nat
  o : Nat

/-- The location fits the packed pointer representation. -/
def Loc.Ok (l : Loc) : Prop := l.b < 4294967296 ∧ l.o < 4294967295

theorem Loc.pack_lt {l : Loc} (h : l.Ok) : ptrPack (.ptr l.b l.o) < 256 ^ 8 := by
  have h256 : (256 : Nat) ^ 8 = 18446744073709551616 := by decide
  rw [h256]
  obtain ⟨h1, h2⟩ := h
  change 1 + l.b * 4294967296 + l.o < 18446744073709551616
  omega

theorem ev_strCmp (loc : Locals) (m : Mem) (ro : Bool) (da db : Loc)
    (adblk bdblk : Block) (x y : Bytes)
    (hda_blk : m da.b = some adblk) (hdb_blk : m db.b = some bdblk)
    (hx_le : da.o + x.length ≤ adblk.length) (hy_le : db.o + y.length ≤ bdblk.length)
    (hx_take : (adblk.drop da.o).take x.length = x) (hy_take : (bdblk.drop db.o).take y.length = y)
    (hxy : x.length = y.length)
    (hdata_a : EvE Gen.prog ⟨loc, m, ro⟩ (.load .ptr (.field (.var 0) 0)) (.ptr da.b da.o))
    (hdata_b : EvE Gen.prog ⟨loc, m, ro⟩ (.load .ptr (.field (.var 1) 0)) (.ptr db.b db.o))
    (hlen64 : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.load (Ty.int IntTy.u32) (.field (.var 0) 8)))
      (.int IntTy.u64 x.length)) :
    EvE Gen.prog ⟨loc, m, ro⟩ strEqCmpExpr
      (.int IntTy.i32 (if x = y then 1 else 0)) := by
  obtain ⟨v, hmc, hv32⟩ := memcmpAt_result_lt
    (m := m) (ba := da.b) (bb := db.b) (oa := da.o) (ob := db.o) (n := x.length)
    hda_blk hdb_blk (by omega) (by omega)
  have hcmp : EvE Gen.prog ⟨loc, m, ro⟩
      (.memcmp (.load .ptr (.field (.var 0) 0))
        (.load .ptr (.field (.var 1) 0))
        (.cast IntTy.u64 (.load (Ty.int IntTy.u32) (.field (.var 0) 8))))
      (.int IntTy.i32 v) :=
    EvE.memcmp hdata_a hdata_b hlen64 hmc
  have hcmpzero : EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .eq (some IntTy.i32)
        (.memcmp (.load .ptr (.field (.var 0) 0))
          (.load .ptr (.field (.var 1) 0))
          (.cast IntTy.u64 (.load (Ty.int IntTy.u32) (.field (.var 0) 8))))
        (.const (.int IntTy.i32 0)))
      (boolVal (v = 0)) :=
    EvE.bin hcmp (EvE.const _) (evalBin_eq_i32_zero v hv32)
  have hveq : (v = 0) ↔ x = y := by
    have hm := memcmpAt_zero_iff hda_blk hdb_blk (by omega) (by omega) hmc
    have hR : (bdblk.drop db.o).take x.length = y := by rw [hxy]; exact hy_take
    rw [hm, hx_take, hR]
  show EvE Gen.prog ⟨loc, m, ro⟩
    (.cond (.bin .eq (some IntTy.i32)
        (.memcmp (.load .ptr (.field (.var 0) 0))
          (.load .ptr (.field (.var 1) 0))
          (.cast IntTy.u64 (.load (Ty.int IntTy.u32) (.field (.var 0) 8))))
        (.const (.int IntTy.i32 0)))
      (.const (.int IntTy.i32 1))
      (.const (.int IntTy.i32 0))) (.int IntTy.i32 (if x = y then 1 else 0))
  by_cases hv0 : v = 0
  · have ht : truthy (boolVal (decide (v = 0))) = .ok true := by
      rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_true_eq.mpr hv0)
    have hxy' : x = y := hveq.mp hv0
    have h : EvE Gen.prog ⟨loc, m, ro⟩
        (.cond (.bin .eq (some IntTy.i32)
            (.memcmp (.load .ptr (.field (.var 0) 0))
              (.load .ptr (.field (.var 1) 0))
              (.cast IntTy.u64 (.load (Ty.int IntTy.u32) (.field (.var 0) 8))))
            (.const (.int IntTy.i32 0)))
          (.const (.int IntTy.i32 1))
          (.const (.int IntTy.i32 0))) (.int IntTy.i32 1) :=
      EvE.cond (bc := true) hcmpzero ht (EvE.const _)
    have hv1 : (if x = y then (1 : Nat) else 0) = 1 := if_pos hxy'
    rw [hv1]
    exact h
  · have hf : truthy (boolVal (decide (v = 0))) = .ok false := by
      rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_false_iff_not.mpr hv0)
    have hxy' : ¬ x = y := fun h => hv0 (hveq.mpr h)
    have h : EvE Gen.prog ⟨loc, m, ro⟩
        (.cond (.bin .eq (some IntTy.i32)
            (.memcmp (.load .ptr (.field (.var 0) 0))
              (.load .ptr (.field (.var 1) 0))
              (.cast IntTy.u64 (.load (Ty.int IntTy.u32) (.field (.var 0) 8))))
            (.const (.int IntTy.i32 0)))
          (.const (.int IntTy.i32 1))
          (.const (.int IntTy.i32 0))) (.int IntTy.i32 0) :=
      EvE.cond (bc := false) hcmpzero hf (EvE.const _)
    have hv1 : (if x = y then (1 : Nat) else 0) = 0 := if_neg hxy'
    rw [hv1]
    exact h

theorem ptrPack_lt (da : Nat) (h : da < 4294967296) :
    ptrPack (.ptr da 0) < 256 ^ 8 := by
  have h256 : (256 : Nat) ^ 8 = 18446744073709551616 := by decide
  rw [h256]
  change 1 + da * 4294967296 + 0 < 18446744073709551616
  omega

theorem ev_str_data_ptr (loc : Locals) (m : Mem) (ro : Bool) (pa : Nat) (ablk : Block) (da : Nat)
    (i : Nat) (h0 : loc i = some (.ptr pa 0)) (hma : m pa = some ablk)
    (hab : 16 ≤ ablk.length)
    (hda : List.take 8 ablk = encodeLE 8 (ptrPack (.ptr da 0)))
    (hda_lt : da < 4294967296) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.load .ptr (.field (.var i) 0)) (.ptr da 0) := by
  have hf : EvE Gen.prog ⟨loc, m, ro⟩ (.field (.var i) 0) (.ptr pa 0) := by
    refine EvE.field (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := i) h0) ?_
    simp [ptrAddN, hma]
  have hpval : ptrPack (.ptr da 0) < 256 ^ 8 := ptrPack_lt da hda_lt
  have hload : load m .ptr (.ptr pa 0) = .ok (.ptr da 0) := by
    have h := load_ptr_of_block m pa ablk 0 (ptrPack (.ptr da 0)) hma (by omega) hpval hda
    rw [ptrUnpack_pack da 0 hda_lt (by decide)] at h
    exact h
  exact EvE.load hf hload

theorem ev_str_len (loc : Locals) (m : Mem) (ro : Bool) (pa : Nat) (ablk : Block) (x : Bytes)
    (i : Nat) (h0 : loc i = some (.ptr pa 0)) (hma : m pa = some ablk)
    (hab : 16 ≤ ablk.length) (hxlen : x.length < 4294967296)
    (halen : List.take 4 (List.drop 8 ablk) = encodeLE 4 x.length) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.load (Ty.int IntTy.u32) (.field (.var i) 8)) (.int IntTy.u32 x.length) :=
  varLoad loc m ro i pa 0 ablk h0 hma 8 IntTy.u32 4 (by rfl) (by omega)
    x.length (by simpa using hxlen) halen

theorem ev_str_len_zero_test (loc : Locals) (m : Mem) (ro : Bool) (pa : Nat) (ablk : Block)
    (x : Bytes) (h0 : loc 0 = some (.ptr pa 0)) (hma : m pa = some ablk)
    (hab : 16 ≤ ablk.length) (hxlen : x.length < 4294967296)
    (halen : List.take 4 (List.drop 8 ablk) = encodeLE 4 x.length) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .eq (some IntTy.u32)
        (.load (Ty.int IntTy.u32) (.field (.var 0) 8))
        (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
      (boolVal (x.length = 0)) := by
  have hla := ev_str_len loc m ro pa ablk x 0 h0 hma hab hxlen halen
  have hzcast : EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u32 (.const (.int IntTy.i32 0))) (.int IntTy.u32 0) := by
    refine EvE.cast (EvE.const _) ?_
    simp [evalCast, IntTy.u32, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]
  exact EvE.bin hla hzcast (evalBin_eq_u32 x.length 0 hxlen (by decide))

theorem ev_str_len64 (loc : Locals) (m : Mem) (ro : Bool) (pa : Nat) (ablk : Block) (x : Bytes)
    (h0 : loc 0 = some (.ptr pa 0)) (hma : m pa = some ablk)
    (hab : 16 ≤ ablk.length) (hxlen : x.length < 4294967296)
    (halen : List.take 4 (List.drop 8 ablk) = encodeLE 4 x.length) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.cast IntTy.u64 (.load (Ty.int IntTy.u32) (.field (.var 0) 8)))
      (.int IntTy.u64 x.length) :=
  evCastU32ToU64 loc m ro x.length _
    hxlen (ev_str_len loc m ro pa ablk x 0 h0 hma hab hxlen halen)

theorem ev_str_len_ne (loc : Locals) (m : Mem) (ro : Bool) (pa pb : Nat)
    (ablk bblk : Block) (x y : Bytes)
    (h0 : loc 0 = some (.ptr pa 0)) (h1 : loc 1 = some (.ptr pb 0))
    (hma : m pa = some ablk) (hmb : m pb = some bblk)
    (hab : 16 ≤ ablk.length) (hbb : 16 ≤ bblk.length)
    (hxlen : x.length < 4294967296) (hylen : y.length < 4294967296)
    (halen : List.take 4 (List.drop 8 ablk) = encodeLE 4 x.length)
    (hblen : List.take 4 (List.drop 8 bblk) = encodeLE 4 y.length) :
    EvE Gen.prog ⟨loc, m, ro⟩
      (.bin .ne (some IntTy.u32)
        (.load (Ty.int IntTy.u32) (.field (.var 0) 8))
        (.load (Ty.int IntTy.u32) (.field (.var 1) 8)))
      (boolVal (x.length ≠ y.length)) :=
  EvE.bin (ev_str_len loc m ro pa ablk x 0 h0 hma hab hxlen halen)
    (ev_str_len loc m ro pb bblk y 1 h1 hmb hbb hylen hblen)
    (evalBin_ne_u32 x.length y.length hxlen hylen)

theorem str_eq_body_rest (loc : Locals) (m : Mem) (ro : Bool) (pa pb da db : Nat)
    (ablk bblk adblk bdblk : Block) (x y : Bytes)
    (h0 : loc 0 = some (.ptr pa 0)) (h1 : loc 1 = some (.ptr pb 0))
    (hma : m pa = some ablk) (hmb : m pb = some bblk)
    (hab : 16 ≤ ablk.length) (hbb : 16 ≤ bblk.length)
    (hxlen : x.length < 4294967296) (hylen : y.length < 4294967296)
    (halen : List.take 4 (List.drop 8 ablk) = encodeLE 4 x.length)
    (hblen : List.take 4 (List.drop 8 bblk) = encodeLE 4 y.length)
    (hda : List.take 8 ablk = encodeLE 8 (ptrPack (.ptr da 0)))
    (hdb : List.take 8 bblk = encodeLE 8 (ptrPack (.ptr db 0)))
    (hda_lt : da < 4294967296) (hdb_lt : db < 4294967296)
    (hda_blk : m da = some adblk) (hdb_blk : m db = some bdblk)
    (hx_le : x.length ≤ adblk.length) (hy_le : y.length ≤ bdblk.length)
    (hx_take : List.take x.length adblk = x) (hy_take : List.take y.length bdblk = y)
    (hxy : x.length = y.length) :
    ExS Gen.prog ⟨loc, m, ro⟩
      (.seq (.ite (.bin .eq (some IntTy.u32)
            (.load (Ty.int IntTy.u32) (.field (.var 0) 8))
            (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
          (.ret (some (.const (.int IntTy.i32 1)))) .skip)
        (.ret (some strEqCmpExpr)))
      (.ret (some (.int IntTy.i32 (if x = y then 1 else 0)))) ⟨loc, m, ro⟩ := by
  have heq0 := ev_str_len_zero_test loc m ro pa ablk x h0 hma hab hxlen halen
  by_cases hz : x.length = 0
  · have hyz : y.length = 0 := by omega
    have hxeqy : x = y := by
      have hx0 : x = [] := List.eq_nil_of_length_eq_zero hz
      have hy0 : y = [] := List.eq_nil_of_length_eq_zero hyz
      rw [hx0, hy0]
    have htt : truthy (boolVal (decide (x.length = 0))) = .ok true := by
      rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_true_eq.mpr hz)
    have hite2 : ExS Gen.prog ⟨loc, m, ro⟩
        (.ite (.bin .eq (some IntTy.u32)
              (.load (Ty.int IntTy.u32) (.field (.var 0) 8))
              (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
            (.ret (some (.const (.int IntTy.i32 1)))) .skip)
        (.ret (some (.int IntTy.i32 1))) ⟨loc, m, ro⟩ :=
      ExS.ite (bc := true) heq0 htt (ExS.ret (EvE.const _))
    have hval : (if x = y then (1 : Nat) else 0) = 1 := if_pos hxeqy
    rw [hval]
    exact ExS.seq_ret hite2
  · have hft : truthy (boolVal (decide (x.length = 0))) = .ok false := by
      rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_false_iff_not.mpr hz)
    have hskip2 : ExS Gen.prog ⟨loc, m, ro⟩
        (.ite (.bin .eq (some IntTy.u32)
              (.load (Ty.int IntTy.u32) (.field (.var 0) 8))
              (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
            (.ret (some (.const (.int IntTy.i32 1)))) .skip)
        .normal ⟨loc, m, ro⟩ :=
      ExS.ite (bc := false) heq0 hft ExS.skip
    have hdata_a := ev_str_data_ptr loc m ro pa ablk da 0 h0 hma hab hda hda_lt
    have hdata_b := ev_str_data_ptr loc m ro pb bblk db 1 h1 hmb hbb hdb hdb_lt
    have hlen64 := ev_str_len64 loc m ro pa ablk x h0 hma hab hxlen halen
    have hcond := ev_strCmp loc m ro ⟨da, 0⟩ ⟨db, 0⟩ adblk bdblk x y hda_blk hdb_blk
      (by simpa using hx_le) (by simpa using hy_le) (by simpa using hx_take)
      (by simpa using hy_take) hxy hdata_a hdata_b hlen64
    exact ExS.seq hskip2 (ExS.ret hcond)

theorem str_eq_correct (loc : Locals) (m : Mem) (ro : Bool) (pa pb da db : Nat)
    (ablk bblk adblk bdblk : Block) (x y : Bytes)
    (h0 : loc 0 = some (.ptr pa 0)) (h1 : loc 1 = some (.ptr pb 0))
    (hma : m pa = some ablk) (hmb : m pb = some bblk)
    (hab : 16 ≤ ablk.length) (hbb : 16 ≤ bblk.length)
    (hxlen : x.length < 4294967296) (hylen : y.length < 4294967296)
    (halen : List.take 4 (List.drop 8 ablk) = encodeLE 4 x.length)
    (hblen : List.take 4 (List.drop 8 bblk) = encodeLE 4 y.length)
    (hda : List.take 8 ablk = encodeLE 8 (ptrPack (.ptr da 0)))
    (hdb : List.take 8 bblk = encodeLE 8 (ptrPack (.ptr db 0)))
    (hda_lt : da < 4294967296) (hdb_lt : db < 4294967296)
    (hda_blk : m da = some adblk) (hdb_blk : m db = some bdblk)
    (hx_le : x.length ≤ adblk.length) (hy_le : y.length ≤ bdblk.length)
    (hx_take : List.take x.length adblk = x) (hy_take : List.take y.length bdblk = y) :
    ExS Gen.prog ⟨loc, m, ro⟩ Gen.tg3__str_eq.body
      (.ret (some (.int IntTy.i32 (if x = y then 1 else 0)))) ⟨loc, m, ro⟩ := by
  show ExS Gen.prog ⟨loc, m, ro⟩
      (.seq (.ite (.bin .ne (some IntTy.u32)
            (.load (Ty.int IntTy.u32) (.field (.var 0) 8))
            (.load (Ty.int IntTy.u32) (.field (.var 1) 8)))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        (.seq (.ite (.bin .eq (some IntTy.u32)
              (.load (Ty.int IntTy.u32) (.field (.var 0) 8))
              (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
            (.ret (some (.const (.int IntTy.i32 1)))) .skip)
          (.ret (some strEqCmpExpr))))
      (.ret (some (.int IntTy.i32 (if x = y then 1 else 0)))) ⟨loc, m, ro⟩
  have hne := ev_str_len_ne loc m ro pa pb ablk bblk x y h0 h1 hma hmb hab hbb
    hxlen hylen halen hblen
  by_cases hxy : x.length = y.length
  · have hnt : truthy (boolVal (decide (x.length ≠ y.length))) = .ok false := by
      rw [truthy_boolVal]
      exact congrArg Res.ok (decide_eq_false_iff_not.mpr (by omega))
    have hskip1 : ExS Gen.prog ⟨loc, m, ro⟩
        (.ite (.bin .ne (some IntTy.u32)
              (.load (Ty.int IntTy.u32) (.field (.var 0) 8))
              (.load (Ty.int IntTy.u32) (.field (.var 1) 8)))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        .normal ⟨loc, m, ro⟩ :=
      ExS.ite (bc := false) hne hnt ExS.skip
    exact ExS.seq hskip1 (str_eq_body_rest loc m ro pa pb da db ablk bblk adblk bdblk x y
      h0 h1 hma hmb hab hbb hxlen hylen halen hblen hda hdb hda_lt hdb_lt hda_blk hdb_blk
      hx_le hy_le hx_take hy_take hxy)
  · have htt : truthy (boolVal (decide (x.length ≠ y.length))) = .ok true := by
      rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_true_eq.mpr hxy)
    have hite : ExS Gen.prog ⟨loc, m, ro⟩
        (.ite (.bin .ne (some IntTy.u32)
              (.load (Ty.int IntTy.u32) (.field (.var 0) 8))
              (.load (Ty.int IntTy.u32) (.field (.var 1) 8)))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        (.ret (some (.int IntTy.i32 0))) ⟨loc, m, ro⟩ :=
      ExS.ite (bc := true) hne htt (ExS.ret (EvE.const _))
    have hneq : ¬ x = y := fun h => hxy (by rw [h])
    have hval : (if x = y then (1 : Nat) else 0) = 0 := if_neg hneq
    rw [hval]
    exact ExS.seq_ret hite

/-! ## `strlen` and `tg3__str_eq_cstr` -/

theorem strlenFrom_eq_of (blk : Block) (n : Nat) :
    ∀ (o : Nat),
      blk[o + n]? = some 0 →
      (∀ i < n, blk[o + i]? ≠ some 0) →
      strlenFrom blk o = some (o + n) := by
  induction n with
  | zero =>
    intro o hnul _
    have hlt : o < blk.length := by
      have := List.getElem?_eq_some_iff.mp hnul
      obtain ⟨h, _⟩ := this
      omega
    have hbyte : blk[o] = 0 := by
      have h2 := List.getElem?_eq_some_iff.mp hnul
      obtain ⟨_, h3⟩ := h2
      simpa using h3
    rw [strlenFrom, dif_pos hlt]
    simp [hbyte]
  | succ n ih =>
    intro o hnul hnonul
    have hlt : o < blk.length := by
      have := List.getElem?_eq_some_iff.mp hnul
      obtain ⟨h, _⟩ := this
      omega
    have hbo : blk[o]? = some blk[o] := List.getElem?_eq_getElem hlt
    have hne0 : blk[o]? ≠ some 0 := by
      have := hnonul 0 (by omega)
      simpa using this
    have hbyte : blk[o] ≠ 0 := by
      intro h0
      apply hne0
      rw [hbo, h0]
    rw [strlenFrom, dif_pos hlt]
    have hif : (if blk[o] = 0 then some o else strlenFrom blk (o + 1))
        = strlenFrom blk (o + 1) := by simp [hbyte]
    rw [hif]
    have hnul' : blk[o + 1 + n]? = some 0 := by
      rw [show o + 1 + n = o + (n + 1) by omega]; exact hnul
    have hnonul' : ∀ i < n, blk[o + 1 + i]? ≠ some 0 := by
      intro i hi
      rw [show o + 1 + i = o + (i + 1) by omega]
      exact hnonul (i + 1) (by omega)
    have := ih (o + 1) hnul' hnonul'
    rw [this]
    congr 1
    omega

theorem getElem?_of_take_drop {blk : Block} {o n : Nat} {cs : Bytes}
    (htake : (blk.drop o).take n = cs) :
    ∀ i < n, blk[o + i]? = cs[i]? := by
  intro i hi
  have h := congrArg (fun l => l[i]?) htake
  rw [take_drop_getElem?] at h
  rw [if_pos hi] at h
  exact h

def strEqCstrCmpExpr : Expr :=
  .cond (.bin .eq (some IntTy.i32)
      (.memcmp (.load .ptr (.field (.var 0) 0)) (.var 1)
        (.cast IntTy.u64 (.load (Ty.int IntTy.u32) (.field (.var 0) 8))))
      (.const (.int IntTy.i32 0)))
    (.const (.int IntTy.i32 1))
    (.const (.int IntTy.i32 0))

theorem ev_strCmpCstr (loc : Locals) (m : Mem) (da cb ob : Nat)
    (adblk cblk : Block) (x cs : Bytes)
    (hda_blk : m da = some adblk) (hcb_blk : m cb = some cblk)
    (hx_le : x.length ≤ adblk.length)
    (hobn : ob + x.length ≤ cblk.length)
    (hx_take : List.take x.length adblk = x)
    (hcs_take : (cblk.drop ob).take x.length = cs)
    (hdata_a : EvE Gen.prog ⟨loc, m, false⟩ (.load .ptr (.field (.var 0) 0)) (.ptr da 0))
    (hd1 : loc 1 = some (.ptr cb ob))
    (hlen64 : EvE Gen.prog ⟨loc, m, false⟩
      (.cast IntTy.u64 (.load (Ty.int IntTy.u32) (.field (.var 0) 8)))
      (.int IntTy.u64 x.length)) :
    EvE Gen.prog ⟨loc, m, false⟩ strEqCstrCmpExpr
      (.int IntTy.i32 (if x = cs then 1 else 0)) := by
  obtain ⟨v, hmc, hv32⟩ := memcmpAt_result_lt (m := m) (ba := da) (bb := cb)
    (oa := 0) (ob := ob) (n := x.length) hda_blk hcb_blk (by omega) (by omega)
  have hcmp : EvE Gen.prog ⟨loc, m, false⟩
      (.memcmp (.load .ptr (.field (.var 0) 0)) (.var 1)
        (.cast IntTy.u64 (.load (Ty.int IntTy.u32) (.field (.var 0) 8))))
      (.int IntTy.i32 v) :=
    EvE.memcmp hdata_a (EvE.var (p := Gen.prog) (s := ⟨loc, m, false⟩) (i := 1) hd1)
      hlen64 hmc
  have hcmpzero : EvE Gen.prog ⟨loc, m, false⟩
      (.bin .eq (some IntTy.i32)
        (.memcmp (.load .ptr (.field (.var 0) 0)) (.var 1)
          (.cast IntTy.u64 (.load (Ty.int IntTy.u32) (.field (.var 0) 8))))
        (.const (.int IntTy.i32 0)))
      (boolVal (v = 0)) :=
    EvE.bin hcmp (EvE.const _) (evalBin_eq_i32_zero v hv32)
  have hveq : (v = 0) ↔ x = cs := by
    have hm := memcmpAt_zero_iff hda_blk hcb_blk (by omega) (by omega) hmc
    have hL : (adblk.drop 0).take x.length = x := by rw [List.drop_zero]; exact hx_take
    rw [hm, hL, hcs_take]
  show EvE Gen.prog ⟨loc, m, false⟩
    (.cond (.bin .eq (some IntTy.i32)
      (.memcmp (.load .ptr (.field (.var 0) 0)) (.var 1)
        (.cast IntTy.u64 (.load (Ty.int IntTy.u32) (.field (.var 0) 8))))
      (.const (.int IntTy.i32 0)))
      (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0)))
    (.int IntTy.i32 (if x = cs then 1 else 0))
  by_cases hv0 : v = 0
  · have ht : truthy (boolVal (decide (v = 0))) = .ok true := by
      rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_true_eq.mpr hv0)
    have hxy' : x = cs := hveq.mp hv0
    have h : EvE Gen.prog ⟨loc, m, false⟩
        (.cond (.bin .eq (some IntTy.i32)
          (.memcmp (.load .ptr (.field (.var 0) 0)) (.var 1)
            (.cast IntTy.u64 (.load (Ty.int IntTy.u32) (.field (.var 0) 8))))
          (.const (.int IntTy.i32 0)))
          (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0))) (.int IntTy.i32 1) :=
      EvE.cond (bc := true) hcmpzero ht (EvE.const _)
    have hv1 : (if x = cs then (1 : Nat) else 0) = 1 := if_pos hxy'
    rw [hv1]
    exact h
  · have hf : truthy (boolVal (decide (v = 0))) = .ok false := by
      rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_false_iff_not.mpr hv0)
    have hxy' : ¬ x = cs := fun h => hv0 (hveq.mpr h)
    have h : EvE Gen.prog ⟨loc, m, false⟩
        (.cond (.bin .eq (some IntTy.i32)
          (.memcmp (.load .ptr (.field (.var 0) 0)) (.var 1)
            (.cast IntTy.u64 (.load (Ty.int IntTy.u32) (.field (.var 0) 8))))
          (.const (.int IntTy.i32 0)))
          (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0))) (.int IntTy.i32 0) :=
      EvE.cond (bc := false) hcmpzero hf (EvE.const _)
    have hv1 : (if x = cs then (1 : Nat) else 0) = 0 := if_neg hxy'
    rw [hv1]
    exact h

def strEqCstrNullExpr : Expr :=
  .cond (.bin .eq (some IntTy.u32)
      (.load (Ty.int IntTy.u32) (.field (.var 0) 8))
      (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
    (.const (.int IntTy.i32 1))
    (.const (.int IntTy.i32 0))

theorem evLnotTrue (loc : Locals) (m : Mem) (ro : Bool) (e : Expr) (v : Val)
    (h : EvE Gen.prog ⟨loc, m, ro⟩ e v) (hv : truthy v = .ok true) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.un .lnot IntTy.i32 e) (boolVal false) := by
  refine EvE.un h ?_
  simp [evalUn, hv]

theorem evLnotFalse (loc : Locals) (m : Mem) (ro : Bool) (e : Expr) (v : Val)
    (h : EvE Gen.prog ⟨loc, m, ro⟩ e v) (hv : truthy v = .ok false) :
    EvE Gen.prog ⟨loc, m, ro⟩ (.un .lnot IntTy.i32 e) (boolVal true) := by
  refine EvE.un h ?_
  simp [evalUn, hv]

theorem str_eq_cstr_null (loc : Locals) (m : Mem) (pa : Nat) (ablk : Block)
    (a : Bytes) (h0 : loc 0 = some (.ptr pa 0)) (h1 : loc 1 = some .null)
    (hma : m pa = some ablk) (hab : 16 ≤ ablk.length)
    (halen : List.take 4 (List.drop 8 ablk) = encodeLE 4 a.length)
    (ha_lt : a.length < 4294967296) :
    ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3__str_eq_cstr.body
      (.ret (some (.int IntTy.i32 (if a = [] then 1 else 0)))) ⟨loc, m, false⟩ := by
  show ExS Gen.prog ⟨loc, m, false⟩
      (.seq (.ite (.un .lnot IntTy.i32 (.var 1))
          (.ret (some strEqCstrNullExpr)) .skip)
        (.seq (.set 2 (.cast IntTy.u32 (.strlen (.var 1))))
          (.seq (.ite (.bin .ne (some IntTy.u32)
                (.load (Ty.int IntTy.u32) (.field (.var 0) 8)) (.var 2))
              (.ret (some (.const (.int IntTy.i32 0)))) .skip)
            (.seq (.ite (.bin .eq (some IntTy.u32)
                  (.load (Ty.int IntTy.u32) (.field (.var 0) 8))
                  (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
                (.ret (some (.const (.int IntTy.i32 1)))) .skip)
              (.ret (some strEqCstrCmpExpr))))))
      (.ret (some (.int IntTy.i32 (if a = [] then 1 else 0)))) ⟨loc, m, false⟩
  have hnull : truthy (.null : Val) = .ok false := rfl
  have hnot := evLnotFalse loc m false (.var 1) .null
    (EvE.var (p := Gen.prog) (s := ⟨loc, m, false⟩) (i := 1) h1) hnull
  have htruth : truthy (boolVal true) = .ok true := truthy_boolVal true
  have heq0 := ev_str_len_zero_test loc m false pa ablk a h0 hma hab ha_lt halen
  have hretcond : EvE Gen.prog ⟨loc, m, false⟩ strEqCstrNullExpr
      (.int IntTy.i32 (if a = [] then 1 else 0)) := by
    show EvE Gen.prog ⟨loc, m, false⟩
      (.cond (.bin .eq (some IntTy.u32)
          (.load (Ty.int IntTy.u32) (.field (.var 0) 8))
          (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
        (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0)))
      (.int IntTy.i32 (if a = [] then 1 else 0))
    by_cases hz : a.length = 0
    · have hnil : a = [] := List.length_eq_zero_iff.mp hz
      have ht : truthy (boolVal (decide (a.length = 0))) = .ok true := by
        rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_true_eq.mpr hz)
      have hv1 : (if a = [] then (1 : Nat) else 0) = 1 := if_pos hnil
      rw [hv1]
      exact EvE.cond (bc := true) heq0 ht (EvE.const _)
    · have hnil : ¬ a = [] := fun h => hz (by rw [h]; rfl)
      have hf : truthy (boolVal (decide (a.length = 0))) = .ok false := by
        rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_false_iff_not.mpr hz)
      have hv0 : (if a = [] then (1 : Nat) else 0) = 0 := if_neg hnil
      rw [hv0]
      exact EvE.cond (bc := false) heq0 hf (EvE.const _)
  have hite : ExS Gen.prog ⟨loc, m, false⟩
      (.ite (.un .lnot IntTy.i32 (.var 1)) (.ret (some strEqCstrNullExpr)) .skip)
      (.ret (some (.int IntTy.i32 (if a = [] then 1 else 0)))) ⟨loc, m, false⟩ :=
    ExS.ite (bc := true) hnot htruth (ExS.ret hretcond)
  exact ExS.seq_ret hite

theorem str_eq_cstr_ptr (loc : Locals) (m : Mem) (pa cb ob da : Nat)
    (ablk cblk adblk : Block) (a cs : Bytes)
    (h0 : loc 0 = some (.ptr pa 0)) (h1 : loc 1 = some (.ptr cb ob))
    (hma : m pa = some ablk) (hcb : m cb = some cblk)
    (hab : 16 ≤ ablk.length)
    (halen : List.take 4 (List.drop 8 ablk) = encodeLE 4 a.length)
    (ha_lt : a.length < 4294967296)
    (hda : List.take 8 ablk = encodeLE 8 (ptrPack (.ptr da 0)))
    (hda_lt : da < 4294967296) (hda_blk : m da = some adblk)
    (ha_le : a.length ≤ adblk.length) (ha_take : List.take a.length adblk = a)
    (hcs_take : (cblk.drop ob).take cs.length = cs)
    (hnul : cblk[ob + cs.length]? = some 0)
    (hnonul : ∀ i < cs.length, cs[i]? ≠ some 0)
    (hcs_lt : cs.length < 4294967296) :
    ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3__str_eq_cstr.body
      (.ret (some (.int IntTy.i32 (if a = cs then 1 else 0))))
      ⟨loc.upd 2 (.int IntTy.u32 cs.length), m, false⟩ := by
  show ExS Gen.prog ⟨loc, m, false⟩
      (.seq (.ite (.un .lnot IntTy.i32 (.var 1))
          (.ret (some strEqCstrNullExpr)) .skip)
        (.seq (.set 2 (.cast IntTy.u32 (.strlen (.var 1))))
          (.seq (.ite (.bin .ne (some IntTy.u32)
                (.load (Ty.int IntTy.u32) (.field (.var 0) 8)) (.var 2))
              (.ret (some (.const (.int IntTy.i32 0)))) .skip)
            (.seq (.ite (.bin .eq (some IntTy.u32)
                  (.load (Ty.int IntTy.u32) (.field (.var 0) 8))
                  (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
                (.ret (some (.const (.int IntTy.i32 1)))) .skip)
              (.ret (some strEqCstrCmpExpr))))))
      (.ret (some (.int IntTy.i32 (if a = cs then 1 else 0))))
      ⟨loc.upd 2 (.int IntTy.u32 cs.length), m, false⟩
  -- the NULL test takes the else branch
  have hptr : truthy (.ptr cb ob : Val) = .ok true := rfl
  have hnot := evLnotTrue loc m false (.var 1) (.ptr cb ob)
    (EvE.var (p := Gen.prog) (s := ⟨loc, m, false⟩) (i := 1) h1) hptr
  have hf : truthy (boolVal false) = .ok false := truthy_boolVal false
  have hskip1 : ExS Gen.prog ⟨loc, m, false⟩
      (.ite (.un .lnot IntTy.i32 (.var 1)) (.ret (some strEqCstrNullExpr)) .skip)
      .normal ⟨loc, m, false⟩ :=
    ExS.ite (bc := false) hnot hf ExS.skip
  -- strlen
  have hstrlenFrom : strlenFrom cblk ob = some (ob + cs.length) := by
    refine strlenFrom_eq_of cblk cs.length ob hnul ?_
    intro i hi
    rw [getElem?_of_take_drop hcs_take i hi]
    exact hnonul i hi
  have hstrlenAt : strlenAt m (.ptr cb ob) = .ok (.int IntTy.u64 cs.length) := by
    simp only [strlenAt, hcb, hstrlenFrom]
    have hsub : ob + cs.length - ob = cs.length := by omega
    rw [hsub]
  have hstrlenE : EvE Gen.prog ⟨loc, m, false⟩ (.strlen (.var 1)) (.int IntTy.u64 cs.length) :=
    EvE.strlen (EvE.var (p := Gen.prog) (s := ⟨loc, m, false⟩) (i := 1) h1) hstrlenAt
  have hcast : EvE Gen.prog ⟨loc, m, false⟩
      (.cast IntTy.u32 (.strlen (.var 1))) (.int IntTy.u32 cs.length) := by
    refine EvE.cast hstrlenE ?_
    simp [evalCast, IntTy.u32, IntTy.u64, IntTy.modulus,
      Nat.mod_eq_of_lt (by omega : cs.length < 4294967296)]
  have hset : ExS Gen.prog ⟨loc, m, false⟩
      (.set 2 (.cast IntTy.u32 (.strlen (.var 1))))
      .normal ⟨loc.upd 2 (.int IntTy.u32 cs.length), m, false⟩ :=
    ExS.set hcast
  let loc2 : Locals := loc.upd 2 (.int IntTy.u32 cs.length)
  have h0' : loc2 0 = some (.ptr pa 0) := by
    show loc.upd 2 (.int IntTy.u32 cs.length) 0 = some (.ptr pa 0)
    simp [Locals.upd, h0]
  have h1' : loc2 1 = some (.ptr cb ob) := by
    show loc.upd 2 (.int IntTy.u32 cs.length) 1 = some (.ptr cb ob)
    simp [Locals.upd, h1]
  have h2' : loc2 2 = some (.int IntTy.u32 cs.length) := by
    show loc.upd 2 (.int IntTy.u32 cs.length) 2 = some (.int IntTy.u32 cs.length)
    simp [Locals.upd]
  -- compare lengths
  have hlen2 := ev_str_len loc2 m false pa ablk a 0 h0' hma hab ha_lt halen
  have hne : EvE Gen.prog ⟨loc2, m, false⟩
      (.bin .ne (some IntTy.u32)
        (.load (Ty.int IntTy.u32) (.field (.var 0) 8)) (.var 2))
      (boolVal (a.length ≠ cs.length)) :=
    EvE.bin hlen2 (EvE.var (p := Gen.prog) (s := ⟨loc2, m, false⟩) (i := 2) h2')
      (evalBin_ne_u32 a.length cs.length ha_lt hcs_lt)
  have heq0 := ev_str_len_zero_test loc2 m false pa ablk a h0' hma hab ha_lt halen
  by_cases hxy : a.length = cs.length
  · have hnt : truthy (boolVal (decide (a.length ≠ cs.length))) = .ok false := by
      rw [truthy_boolVal]
      exact congrArg Res.ok (decide_eq_false_iff_not.mpr (by omega))
    have hskipne : ExS Gen.prog ⟨loc2, m, false⟩
        (.ite (.bin .ne (some IntTy.u32)
              (.load (Ty.int IntTy.u32) (.field (.var 0) 8)) (.var 2))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        .normal ⟨loc2, m, false⟩ :=
      ExS.ite (bc := false) hne hnt ExS.skip
    by_cases hz : a.length = 0
    · have hcsz : cs.length = 0 := by omega
      have hac : a = cs := by
        have ha0 : a = [] := List.eq_nil_of_length_eq_zero hz
        have hc0 : cs = [] := List.eq_nil_of_length_eq_zero hcsz
        rw [ha0, hc0]
      have htt : truthy (boolVal (decide (a.length = 0))) = .ok true := by
        rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_true_eq.mpr hz)
      have hite_eq0 : ExS Gen.prog ⟨loc2, m, false⟩
          (.ite (.bin .eq (some IntTy.u32)
                (.load (Ty.int IntTy.u32) (.field (.var 0) 8))
                (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
              (.ret (some (.const (.int IntTy.i32 1)))) .skip)
          (.ret (some (.int IntTy.i32 1))) ⟨loc2, m, false⟩ :=
        ExS.ite (bc := true) heq0 htt (ExS.ret (EvE.const _))
      have hval : (if a = cs then (1 : Nat) else 0) = 1 := if_pos hac
      rw [hval]
      exact ExS.seq hskip1 (ExS.seq hset (ExS.seq hskipne (ExS.seq_ret hite_eq0)))
    · have hft : truthy (boolVal (decide (a.length = 0))) = .ok false := by
        rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_false_iff_not.mpr hz)
      have hskip0 : ExS Gen.prog ⟨loc2, m, false⟩
          (.ite (.bin .eq (some IntTy.u32)
                (.load (Ty.int IntTy.u32) (.field (.var 0) 8))
                (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
              (.ret (some (.const (.int IntTy.i32 1)))) .skip)
          .normal ⟨loc2, m, false⟩ :=
        ExS.ite (bc := false) heq0 hft ExS.skip
      have hdata_a := ev_str_data_ptr loc2 m false pa ablk da 0 h0' hma hab hda hda_lt
      have hlen64 := ev_str_len64 loc2 m false pa ablk a h0' hma hab ha_lt halen
      have hcs_take_x : (cblk.drop ob).take a.length = cs := by
        rw [hxy]; exact hcs_take
      have hobn : ob + a.length ≤ cblk.length := by
        have := List.getElem?_eq_some_iff.mp hnul
        obtain ⟨h, _⟩ := this
        omega
      have hcmp := ev_strCmpCstr loc2 m da cb ob adblk cblk a cs hda_blk hcb
        ha_le hobn ha_take hcs_take_x hdata_a h1' hlen64
      exact ExS.seq hskip1 (ExS.seq hset (ExS.seq hskipne (ExS.seq hskip0 (ExS.ret hcmp))))
  · have htt : truthy (boolVal (decide (a.length ≠ cs.length))) = .ok true := by
      rw [truthy_boolVal]; exact congrArg Res.ok (decide_eq_true_eq.mpr hxy)
    have hite_ne : ExS Gen.prog ⟨loc2, m, false⟩
        (.ite (.bin .ne (some IntTy.u32)
              (.load (Ty.int IntTy.u32) (.field (.var 0) 8)) (.var 2))
            (.ret (some (.const (.int IntTy.i32 0)))) .skip)
        (.ret (some (.int IntTy.i32 0))) ⟨loc2, m, false⟩ :=
      ExS.ite (bc := true) hne htt (ExS.ret (EvE.const _))
    have hneq : ¬ a = cs := fun h => hxy (by rw [h])
    have hval : (if a = cs then (1 : Nat) else 0) = 0 := if_neg hneq
    rw [hval]
    exact ExS.seq hskip1 (ExS.seq hset (ExS.seq_ret hite_ne))
end GlTF.C.Proofs
