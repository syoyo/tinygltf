import GlTF.C.Proofs.T3DataUriGlue
import GlTF.Json
namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem evalCast_u8_i32 (n : Nat) (hn : n < 256) :
    evalCast IntTy.i32 (.int IntTy.u8 n) = .ok (.int IntTy.i32 n) := by
  simp [evalCast, IntTy.i32, IntTy.u8, IntTy.modulus,
    Nat.mod_eq_of_lt (by omega : n < 4294967296)]

def swCond : Expr := .bin .lt none (.var 0) (.var 1)
def swLoad : Stmt := .set 2 (.cast ⟨8, false⟩ (.load (.int ⟨8, true⟩) (.var 0)))
def swCmp (k : Nat) : Expr :=
  .bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 2)) (.const (.int ⟨32, true⟩ k))
def swWsCond : Expr :=
  .land (.land (.land (swCmp 32) (swCmp 10)) (swCmp 13)) (swCmp 9)
def swIncr : Stmt := .set 0 (.field (.var 0) 1)
def swBody : Stmt :=
  .ite swCond (.seq swLoad (.seq (.ite swWsCond .brk .skip) swIncr)) .brk

theorem sw_loop_eq : Gen.tg3json__skip_ws_loop0 = .loop swBody .skip := by
  simp only [Gen.tg3json__skip_ws_loop0, swBody, swCond, swLoad, swCmp, swWsCond,
    swIncr]

theorem sw_body_eq : Gen.tg3json__skip_ws.body =
    .seq Gen.tg3json__skip_ws_loop0 (.ret (some (.var 0))) := rfl

theorem evSwCond (loc : Locals) (m : Mem) (ro : Bool) (pb o e : Nat)
    (h0 : loc 0 = some (.ptr pb o)) (h1 : loc 1 = some (.ptr pb e)) :
    EvE Gen.prog ⟨loc, m, ro⟩ swCond (boolVal (decide (o < e))) := by
  refine EvE.bin (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 0) h0)
    (EvE.var (p := Gen.prog) (s := ⟨loc, m, ro⟩) (i := 1) h1) ?_
  simp [evalBin, isPtr, ptrRel]

theorem evSwCmp (loc : Locals) (m : Mem) (bk : Block) (pb o k : Nat) (c : UInt8)
    (h0 : loc 0 = some (.ptr pb o)) (hm : m pb = some bk) (hk : k < 2147483648)
    (h2 : loc 2 = some (.int IntTy.u8 c.toNat)) (hv : c.toNat < 256) :
    EvE Gen.prog ⟨loc, m, false⟩ (swCmp k) (boolVal (decide (c.toNat ≠ k))) := by
  have hc := EvE.var (p := Gen.prog) (s := ⟨loc, m, false⟩) (i := 2) h2
  have hcast : EvE Gen.prog ⟨loc, m, false⟩ (.cast ⟨32, true⟩ (.var 2))
      (.int IntTy.i32 c.toNat) :=
    EvE.cast hc (evalCast_u8_i32 c.toNat hv)
  exact EvE.bin hcast (EvE.const _) (evalBin_ne_i32 c.toNat k (by omega) (by omega))

theorem wsCond_bool_eq (c : UInt8) :
    (((decide (c.toNat ≠ 32) && decide (c.toNat ≠ 10)) && decide (c.toNat ≠ 13)) &&
      decide (c.toNat ≠ 9)) = !isWs c := by
  have hnat : ∀ k : Nat, k < 256 → (UInt8.ofNat k).toNat = k := by
    intro k hk
    have h := UInt8.toNat_ofNat (n := k)
    rw [Nat.mod_eq_of_lt hk] at h
    exact h
  have ht : ∀ k : Nat, k < 256 → (c.toNat = k ↔ c = UInt8.ofNat k) := by
    intro k hk
    constructor
    · intro h
      apply UInt8.toNat_inj.mp
      rw [h, hnat k hk]
    · intro h
      rw [h]
      exact hnat k hk
  have h32 : decide (c.toNat ≠ 32) = !decide (c = 0x20) := by
    have := ht 32 (by decide)
    by_cases h : c.toNat = 32
    · have hc : c = 0x20 := this.mp h
      simp [h, hc]
    · have hc : c ≠ 0x20 := fun hc => h (this.mpr hc)
      simp [h, hc]
  have h10 : decide (c.toNat ≠ 10) = !decide (c = 0x0A) := by
    have := ht 10 (by decide)
    by_cases h : c.toNat = 10
    · have hc : c = 0x0A := this.mp h
      simp [h, hc]
    · have hc : c ≠ 0x0A := fun hc => h (this.mpr hc)
      simp [h, hc]
  have h13 : decide (c.toNat ≠ 13) = !decide (c = 0x0D) := by
    have := ht 13 (by decide)
    by_cases h : c.toNat = 13
    · have hc : c = 0x0D := this.mp h
      simp [h, hc]
    · have hc : c ≠ 0x0D := fun hc => h (this.mpr hc)
      simp [h, hc]
  have h9 : decide (c.toNat ≠ 9) = !decide (c = 0x09) := by
    have := ht 9 (by decide)
    by_cases h : c.toNat = 9
    · have hc : c = 0x09 := this.mp h
      simp [h, hc]
    · have hc : c ≠ 0x09 := fun hc => h (this.mpr hc)
      simp [h, hc]
  rw [h32, h10, h13, h9]
  unfold isWs
  -- Bool expression `!a && !b && !c && !d = !(a || b || c || d)`? prove by cases
  cases (decide (c = 0x20)) <;> cases (decide (c = 0x0A)) <;>
    cases (decide (c = 0x0D)) <;> cases (decide (c = 0x09)) <;> rfl

theorem evSwWsCond (loc : Locals) (m : Mem) (pb o : Nat) (bk : Block) (c : UInt8)
    (h0 : loc 0 = some (.ptr pb o)) (hm : m pb = some bk)
    (h2 : loc 2 = some (.int IntTy.u8 c.toNat)) (hv : c.toNat < 256) :
    EvE Gen.prog ⟨loc, m, false⟩ swWsCond (boolVal (!isWs c)) := by
  have hcmp : ∀ k (hk : k < 2147483648),
      EvE Gen.prog ⟨loc, m, false⟩ (swCmp k) (boolVal (decide (c.toNat ≠ k))) :=
    fun k hk => evSwCmp loc m bk pb o k c h0 hm hk h2 hv
  have h1 := hcmp 32 (by decide)
  have h2' := hcmp 10 (by decide)
  have h3 := hcmp 13 (by decide)
  have h4 := hcmp 9 (by decide)
  have hl12 := evLandBool loc m false (swCmp 32) (swCmp 10) _ _ h1 h2'
  have hl123 := evLandBool loc m false (.land (swCmp 32) (swCmp 10)) (swCmp 13) _ _ hl12 h3
  have hl1234 := evLandBool loc m false
    (.land (.land (swCmp 32) (swCmp 10)) (swCmp 13)) (swCmp 9) _ _ hl123 h4
  have := hl1234
  -- result boolVal ((((decide... )&&...))...)
  have hbeq := wsCond_bool_eq c
  -- rewrite bool inside boolVal via congrArg
  rw [show ((((decide (c.toNat ≠ 32) && decide (c.toNat ≠ 10)) &&
      decide (c.toNat ≠ 13)) && decide (c.toNat ≠ 9))) = !isWs c from hbeq] at this
  simpa [swWsCond] using this

-- skipWs slice decomposition when off < e
theorem sw_slice_step (blk : Block) (off e : Nat) (hoff : off < e) (he : e ≤ blk.length)
    (c : UInt8) (hc : blk[off]? = some c) :
    List.take (e - off) (List.drop off blk) =
      c :: List.take (e - (off + 1)) (List.drop (off + 1) blk) := by
  have hget : blk[off] = c := by
    have hlt : off < blk.length := by omega
    have hsome := List.getElem?_eq_getElem hlt
    rw [hsome] at hc
    exact Option.some.inj hc
  have hdrop : List.drop off blk = c :: List.drop (off + 1) blk := by
    rw [List.drop_eq_getElem_cons (by omega), hget]
  have hlen : e - off = (e - (off + 1)) + 1 := by omega
  rw [hlen, hdrop, List.take_succ_cons]


theorem swLoop_exs
    (loc : Locals) (m : Mem) (pb o e : Nat) (blk : Block)
    (h0 : loc 0 = some (.ptr pb o)) (h1 : loc 1 = some (.ptr pb e))
    (hm : m pb = some blk) (hb : e ≤ blk.length) :
    ∀ (r off : Nat) (loc : Locals), r = e - off → off ≤ e →
      loc 0 = some (.ptr pb off) → loc 1 = some (.ptr pb e) →
      ∃ l', ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3json__skip_ws_loop0 .normal
        ⟨l', m, false⟩ ∧
        l' 0 = some (.ptr pb
          (e - (skipWs (List.take (e - off) (List.drop off blk))).length)) := by
  intro r
  induction r with
  | zero =>
    intro off loc hr hle hl0 hl1
    have hoe : off = e := by omega
    subst hoe
    have hcondF : EvE Gen.prog ⟨loc, m, false⟩ swCond (boolVal false) := by
      have := evSwCond loc m false pb off off hl0 hl1
      simpa using this
    have hbrk : ExS Gen.prog ⟨loc, m, false⟩ swBody .brk ⟨loc, m, false⟩ := by
      unfold swBody
      exact ExS.ite (a := .seq swLoad (.seq (.ite swWsCond .brk .skip) swIncr))
        (b := .brk) (bc := false) hcondF (truthy_boolVal false) ExS.brk
    have hloop := ExS.loop_brk (body := swBody) (step := .skip) hbrk
    have hslice0 : List.take (off - off) (List.drop off blk) = [] := by
      simp
    have hres : off - (skipWs (List.take (off - off) (List.drop off blk))).length = off := by
      simp [skipWs]
    refine ⟨loc, by rw [sw_loop_eq]; exact hloop, ?_⟩
    rw [hres]; exact hl0
  | succ k ih =>
    intro off loc hr hle hl0 hl1
    have hlt : off < e := by omega
    have hofflen : off < blk.length := by omega
    let c : UInt8 := blk[off]'hofflen
    have hcget : blk[off]? = some c := by
      show blk[off]? = some (blk[off]'hofflen)
      exact List.getElem?_eq_getElem hofflen
    have hslice : List.take (e - off) (List.drop off blk) =
        c :: List.take (e - (off + 1)) (List.drop (off + 1) blk) :=
      sw_slice_step blk off e hlt hb c hcget
    have hslice_len : (List.take (e - off) (List.drop off blk)).length = e - off := by
      rw [List.length_take, List.length_drop]
      omega
    have hcondT : EvE Gen.prog ⟨loc, m, false⟩ swCond (boolVal true) := by
      have := evSwCond loc m false pb off e hl0 hl1
      simpa [hlt] using this
    have hload : EvE Gen.prog ⟨loc, m, false⟩
        (.load (.int ⟨8, true⟩) (.var 0)) (.int IntTy.i8 c.toNat) :=
      EvE.load (EvE.var (p := Gen.prog) (s := ⟨loc, m, false⟩) (i := 0) hl0)
        (load_i8_byte m pb blk off c hm hofflen hcget)
    have hcast : EvE Gen.prog ⟨loc, m, false⟩
        (.cast ⟨8, false⟩ (.load (.int ⟨8, true⟩) (.var 0))) (.int IntTy.u8 c.toNat) :=
      EvE.cast hload (evalCast_u8_i8_byte c.toNat (UInt8.toNat_lt c))
    have hsetC : ExS Gen.prog ⟨loc, m, false⟩ swLoad .normal
        ⟨loc.upd 2 (.int IntTy.u8 c.toNat), m, false⟩ := ExS.set hcast
    let l2 := loc.upd 2 (.int IntTy.u8 c.toNat)
    have hl20 : l2 0 = some (.ptr pb off) := by simp [l2, Locals.upd, hl0]
    have hl21 : l2 1 = some (.ptr pb e) := by simp [l2, Locals.upd, hl1]
    have hl22 : l2 2 = some (.int IntTy.u8 c.toNat) := by simp [l2, Locals.upd]
    have hwsEv := evSwWsCond l2 m pb off blk c hl20 hm hl22 (UInt8.toNat_lt c)
    cases hws : isWs c with
    | true =>
      -- c is whitespace: skip it and continue with p+1
      have hwsF : EvE Gen.prog ⟨l2, m, false⟩ swWsCond (boolVal false) := by
        have := hwsEv
        rw [hws] at this
        simpa using this
      have hinnerSkip : ExS Gen.prog ⟨l2, m, false⟩
          (.ite swWsCond .brk .skip) .normal ⟨l2, m, false⟩ :=
        ExS.ite (a := .brk) (b := .skip) (bc := false) hwsF
          (truthy_boolVal false) ExS.skip
      have hfield : EvE Gen.prog ⟨l2, m, false⟩ (.field (.var 0) 1)
          (.ptr pb (off + 1)) := by
        refine EvE.field (EvE.var (p := Gen.prog) (s := ⟨l2, m, false⟩) (i := 0) hl20) ?_
        simp [ptrAddN, hm, show off + 1 ≤ blk.length by omega]
      have hsetP : ExS Gen.prog ⟨l2, m, false⟩ swIncr .normal
          ⟨l2.upd 0 (.ptr pb (off + 1)), m, false⟩ :=
        ExS.set hfield
      have hinnerSeq : ExS Gen.prog ⟨l2, m, false⟩
          (.seq (.ite swWsCond .brk .skip) swIncr) .normal
          ⟨l2.upd 0 (.ptr pb (off + 1)), m, false⟩ :=
        ExS.seq hinnerSkip hsetP
      have hbodyTrue : ExS Gen.prog ⟨loc, m, false⟩ swBody .normal
          ⟨l2.upd 0 (.ptr pb (off + 1)), m, false⟩ := by
        unfold swBody
        exact ExS.ite (a := .seq swLoad (.seq (.ite swWsCond .brk .skip) swIncr))
          (b := .brk) (bc := true) hcondT (truthy_boolVal true)
          (ExS.seq hsetC hinnerSeq)
      let l3 := l2.upd 0 (.ptr pb (off + 1))
      have hl30 : l3 0 = some (.ptr pb (off + 1)) := by simp [l3, Locals.upd]
      have hl31 : l3 1 = some (.ptr pb e) := by simp [l3, l2, Locals.upd, hl1]
      have hrec := ih (off + 1) l3 (by omega) (by omega) hl30 hl31
      obtain ⟨l', hl', hl'0⟩ := hrec
      have hloopT : ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3json__skip_ws_loop0 .normal
          ⟨l', m, false⟩ := by
        rw [sw_loop_eq]
        refine ExS.loop_next (body := swBody) (step := .skip) hbodyTrue
          (Or.inl rfl) ExS.skip ?_
        rw [← sw_loop_eq]
        exact hl'
      refine ⟨l', hloopT, ?_⟩
      rw [hslice, skipWs_cons_ws hws]
      exact hl'0
    | false =>
      -- c is not whitespace: the loop breaks here
      have hwsT : EvE Gen.prog ⟨l2, m, false⟩ swWsCond (boolVal true) := by
        have := hwsEv
        rw [hws] at this
        simpa using this
      have hinnerBrk : ExS Gen.prog ⟨l2, m, false⟩
          (.ite swWsCond .brk .skip) .brk ⟨l2, m, false⟩ :=
        ExS.ite (a := .brk) (b := .skip) (bc := true) hwsT
          (truthy_boolVal true) ExS.brk
      have hinnerSeqBrk : ExS Gen.prog ⟨l2, m, false⟩
          (.seq (.ite swWsCond .brk .skip) swIncr) .brk ⟨l2, m, false⟩ :=
        ExS.seq_brk hinnerBrk
      have hbodyBrk : ExS Gen.prog ⟨loc, m, false⟩ swBody .brk
          ⟨l2, m, false⟩ := by
        unfold swBody
        exact ExS.ite (a := .seq swLoad (.seq (.ite swWsCond .brk .skip) swIncr))
          (b := .brk) (bc := true) hcondT (truthy_boolVal true)
          (ExS.seq hsetC hinnerSeqBrk)
      have hloopB := ExS.loop_brk (body := swBody) (step := .skip) hbodyBrk
      have hskipSlice : skipWs (List.take (e - off) (List.drop off blk)) =
          List.take (e - off) (List.drop off blk) := by
        rw [hslice]
        exact skipWs_cons_nows hws
      refine ⟨l2, by rw [sw_loop_eq]; exact hloopB, ?_⟩
      rw [hskipSlice, hslice_len]
      have hsub : e - (e - off) = off := by omega
      rw [hsub]
      exact hl20

theorem skip_ws_correct
    (loc : Locals) (m : Mem) (pb o e : Nat) (blk : Block)
    (h0 : loc 0 = some (.ptr pb o)) (h1 : loc 1 = some (.ptr pb e))
    (hm : m pb = some blk) (hb : e ≤ blk.length) (hoe : o ≤ e) :
    let res := skipWs (List.take (e - o) (List.drop o blk))
    ∃ l', ExS Gen.prog ⟨loc, m, false⟩ Gen.tg3json__skip_ws.body
        (.ret (some (.ptr pb (e - res.length)))) ⟨l', m, false⟩ := by
  intro res
  have hloop := swLoop_exs loc m pb o e blk h0 h1 hm hb (e - o) o loc rfl hoe h0 h1
  obtain ⟨l', hl', hl'0⟩ := hloop
  have hretEv : EvE Gen.prog ⟨l', m, false⟩ (.var 0)
      (.ptr pb (e - res.length)) :=
    EvE.var (p := Gen.prog) (s := ⟨l', m, false⟩) (i := 0) hl'0
  refine ⟨l', ?_⟩
  rw [sw_body_eq]
  exact ExS.seq hl' (ExS.ret hretEv)

end GlTF.C.Proofs
