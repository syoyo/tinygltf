/-
  T4: wrapper `tg3json__parse_f64_c` (fid 100).

  Composes the scan (`T4F64Scan`) and rounding (`T4F64Round`) refinements
  with the final `double` bitcast/store and the two return-value checks.
-/
import GlTF.C.Proofs.T4F64Round

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-! ## Block-length preservation for store-only programs -/

/-- Statements that cannot allocate, free, copy, call, or otherwise change the
    set of blocks or the length of any block (only in-place stores). -/
private def storeOnlyB : Stmt → Bool
  | .skip => true
  | .set _ _ => true
  | .store _ _ _ => true
  | .seq a b => storeOnlyB a && storeOnlyB b
  | .ite _ a b => storeOnlyB a && storeOnlyB b
  | .loop body step => storeOnlyB body && storeOnlyB step
  | .brk => true
  | .cont => true
  | .ret _ => true
  | _ => false

private theorem scanBody_storeOnly : storeOnlyB Gen.tg3json__f64_scan.body = true := by
  decide

private theorem bind_ok_inv {α β : Type} {f : Res α} {g : α → Res β} {z : β}
    (h : f.bind g = .ok z) : ∃ a, f = .ok a ∧ g a = .ok z := by
  cases f with
  | ok a => exact ⟨a, rfl, h⟩
  | ub => cases h
  | timeout => cases h

private theorem writeBytes_exists_len {m : Mem} {b' o : Nat} {bs : Block} {m' : Mem}
    (h : writeBytes m b' o bs = .ok m')
    (b : Nat) (blk0 : Block) (h0 : m b = some blk0) :
    ∃ blk1, m' b = some blk1 ∧ blk1.length = blk0.length := by
  unfold writeBytes at h
  cases hm : m b' with
  | none => rw [hm] at h; cases h
  | some blk =>
    rw [hm] at h
    dsimp only at h
    by_cases hbound : o + bs.length ≤ blk.length
    · rw [if_pos hbound] at h
      injection h with hmm
      subst hmm
      by_cases hb : b = b'
      · subst hb
        rw [hm] at h0
        injection h0 with h0eq
        subst h0eq
        refine ⟨splice blk o bs, ?_, ?_⟩
        · simp [Mem.upd, splice, List.append_assoc]
        · simpa using splice_length blk o bs hbound
      · refine ⟨blk0, ?_, rfl⟩
        simp [Mem.upd, hb, h0]
    · rw [if_neg hbound] at h; cases h

private theorem store_exists_len {m : Mem} {ty : Ty} {p : Val} {v : Val} {m' : Mem}
    (hst : C.store m ty p v = .ok m')
    (b : Nat) (blk0 : Block) (h0 : m b = some blk0) :
    ∃ blk1, m' b = some blk1 ∧ blk1.length = blk0.length := by
  cases p with
  | null => simp only [C.store] at hst; cases hst
  | f64 _ => simp only [C.store] at hst; cases hst
  | int _ _ => simp only [C.store] at hst; cases hst
  | ptr b' o =>
    cases ty with
    | int t =>
      cases v with
      | null => simp only [C.store] at hst; cases hst
      | f64 _ => simp only [C.store] at hst; cases hst
      | ptr _ _ => simp only [C.store] at hst; cases hst
      | int t2 n =>
        simp only [C.store] at hst
        by_cases ht : t = t2
        · rw [if_pos ht] at hst
          exact writeBytes_exists_len hst b blk0 h0
        · rw [if_neg ht] at hst; cases hst
    | f64 =>
      cases v with
      | f64 n =>
        exact writeBytes_exists_len
          (m := m) (b' := b') (o := o) (bs := encodeLE 8 n)
          (by simpa [C.store] using hst) b blk0 h0
      | null => simp only [C.store] at hst; cases hst
      | int _ _ => simp only [C.store] at hst; cases hst
      | ptr _ _ => simp only [C.store] at hst; cases hst
    | ptr =>
      exact writeBytes_exists_len
        (m := m) (b' := b') (o := o) (bs := encodeLE 8 (ptrPack v))
        (by simpa [C.store] using hst) b blk0 h0

private theorem execStmt_exists_len (p : Prog) :
    ∀ (fuel : Nat) (s : State) (st : Stmt) (o : Outcome) (s' : State)
      (bi : Nat) (blk0 : Block),
      storeOnlyB st = true →
      execStmt p fuel s st = .ok (o, s') →
      s.mem bi = some blk0 →
      ∃ blk1, s'.mem bi = some blk1 ∧ blk1.length = blk0.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro s st o s' bi blk0 hso hex h0
    simp [execStmt] at hex
  | succ n ih =>
    intro s st o s' bi blk0 hso hex h0
    cases st with
    | skip =>
      simp only [execStmt] at hex
      injection hex with hp
      injection hp with ho hs
      subst hs
      exact ⟨blk0, h0, rfl⟩
    | set i e =>
      simp only [execStmt, bind] at hex
      rcases bind_ok_inv hex with ⟨v, hev, hrest⟩
      simp only [Res.pure_eq] at hrest
      injection hrest with hp
      injection hp with ho hs
      subst hs
      exact ⟨blk0, h0, rfl⟩
    | store ty a e =>
      simp only [execStmt, bind] at hex
      rcases bind_ok_inv hex with ⟨pa, ha, hrest⟩
      rcases bind_ok_inv hrest with ⟨v, he, hrest⟩
      rcases bind_ok_inv hrest with ⟨u, hguard, hrest⟩
      rcases bind_ok_inv hrest with ⟨m', hst, hfin⟩
      simp only [Res.pure_eq] at hfin
      injection hfin with hp
      injection hp with ho hs
      subst hs
      obtain ⟨blk1, h1, hlen⟩ := store_exists_len hst bi blk0 h0
      exact ⟨blk1, by simpa using h1, hlen⟩
    | eval e => simp [storeOnlyB] at hso
    | call dst f args => simp [storeOnlyB] at hso
    | callS dst f args => simp [storeOnlyB] at hso
    | alloc dst e => simp [storeOnlyB] at hso
    | sink args => simp [storeOnlyB] at hso
    | ext k dst args => simp [storeOnlyB] at hso
    | free pe se => simp [storeOnlyB] at hso
    | freeAny pe => simp [storeOnlyB] at hso
    | memcpy de se ne => simp [storeOnlyB] at hso
    | seq sa sb =>
      simp only [storeOnlyB, Bool.and_eq_true] at hso
      obtain ⟨hsoa, hsob⟩ := hso
      simp only [execStmt, bind] at hex
      rcases bind_ok_inv hex with ⟨p1, hexa, hrest⟩
      rcases p1 with ⟨o1, s1⟩
      obtain ⟨blk1, hs1b, hlen1⟩ := ih s sa o1 s1 bi blk0 hsoa hexa h0
      cases o1 with
      | normal =>
        simp only at hrest
        obtain ⟨blk2, h2, hlen2⟩ := ih s1 sb o s' bi blk1 hsob hrest hs1b
        exact ⟨blk2, h2, by rw [hlen2, hlen1]⟩
      | brk =>
        simp only at hrest
        simp only [Res.pure_eq] at hrest
        injection hrest with hp
        injection hp with ho hs
        subst hs
        exact ⟨blk1, hs1b, hlen1⟩
      | cont =>
        simp only at hrest
        simp only [Res.pure_eq] at hrest
        injection hrest with hp
        injection hp with ho hs
        subst hs
        exact ⟨blk1, hs1b, hlen1⟩
      | ret v =>
        simp only at hrest
        simp only [Res.pure_eq] at hrest
        injection hrest with hp
        injection hp with ho hs
        subst hs
        exact ⟨blk1, hs1b, hlen1⟩
    | ite c sa sb =>
      simp only [storeOnlyB, Bool.and_eq_true] at hso
      obtain ⟨hsoa, hsob⟩ := hso
      simp only [execStmt, bind] at hex
      rcases bind_ok_inv hex with ⟨vc, hc, hrest⟩
      rcases bind_ok_inv hrest with ⟨bc, hbc, hrest⟩
      split at hrest
      · exact ih s sa o s' bi blk0 hsoa hrest h0
      · exact ih s sb o s' bi blk0 hsob hrest h0
    | loop body step =>
      simp only [storeOnlyB, Bool.and_eq_true] at hso
      obtain ⟨hsobody, hsostep⟩ := hso
      have hsoLoop : storeOnlyB (.loop body step) = true := by
        simp [storeOnlyB, hsobody, hsostep]
      simp only [execStmt, bind] at hex
      rcases bind_ok_inv hex with ⟨p1, hbody, hrest⟩
      rcases p1 with ⟨o1, s1⟩
      obtain ⟨blk1, hs1b, hlen1⟩ := ih s body o1 s1 bi blk0 hsobody hbody h0
      cases o1 with
      | brk =>
        simp only at hrest
        simp only [Res.pure_eq] at hrest
        injection hrest with hp
        injection hp with ho hs
        subst hs
        exact ⟨blk1, hs1b, hlen1⟩
      | ret v =>
        simp only at hrest
        simp only [Res.pure_eq] at hrest
        injection hrest with hp
        injection hp with ho hs
        subst hs
        exact ⟨blk1, hs1b, hlen1⟩
      | normal =>
        simp only at hrest
        rcases bind_ok_inv hrest with ⟨p2, hstep, hrest2⟩
        rcases p2 with ⟨o2, s2⟩
        obtain ⟨blk2, hs2b, hlen2⟩ := ih s1 step o2 s2 bi blk1 hsostep hstep hs1b
        cases o2 with
        | normal =>
          simp only at hrest2
          obtain ⟨blk3, h3, hlen3⟩ :=
            ih s2 (.loop body step) o s' bi blk2 hsoLoop hrest2 hs2b
          exact ⟨blk3, h3, by rw [hlen3, hlen2, hlen1]⟩
        | brk => simp at hrest2
        | cont => simp at hrest2
        | ret v => simp at hrest2
      | cont =>
        simp only at hrest
        rcases bind_ok_inv hrest with ⟨p2, hstep, hrest2⟩
        rcases p2 with ⟨o2, s2⟩
        obtain ⟨blk2, hs2b, hlen2⟩ := ih s1 step o2 s2 bi blk1 hsostep hstep hs1b
        cases o2 with
        | normal =>
          simp only at hrest2
          obtain ⟨blk3, h3, hlen3⟩ :=
            ih s2 (.loop body step) o s' bi blk2 hsoLoop hrest2 hs2b
          exact ⟨blk3, h3, by rw [hlen3, hlen2, hlen1]⟩
        | brk => simp at hrest2
        | cont => simp at hrest2
        | ret v => simp at hrest2
    | brk =>
      simp only [execStmt] at hex
      injection hex with hp
      injection hp with ho hs
      subst hs
      exact ⟨blk0, h0, rfl⟩
    | cont =>
      simp only [execStmt] at hex
      injection hex with hp
      injection hp with ho hs
      subst hs
      exact ⟨blk0, h0, rfl⟩
    | ret e =>
      cases e with
      | none =>
        simp only [execStmt] at hex
        injection hex with hp
        injection hp with ho hs
        subst hs
        exact ⟨blk0, h0, rfl⟩
      | some ex =>
        simp only [execStmt, bind] at hex
        rcases bind_ok_inv hex with ⟨v, hev, hrest⟩
        simp only [Res.pure_eq] at hrest
        injection hrest with hp
        injection hp with ho hs
        subst hs
        exact ⟨blk0, h0, rfl⟩

private theorem exs_exists_len {p : Prog} {s : State} {st : Stmt} {o : Outcome} {s' : State}
    (hso : storeOnlyB st = true) (h : ExS p s st o s')
    (b : Nat) (blk0 : Block) (h0 : s.mem b = some blk0) :
    ∃ blk1, s'.mem b = some blk1 ∧ blk1.length = blk0.length := by
  obtain ⟨K, hK⟩ := h
  exact execStmt_exists_len p K s st o s' b blk0 hso (hK K (Nat.le_refl K)) h0

/-! ## Memory-store and evaluation glue -/

/-- Storing a binary64 bit pattern writes exactly those 8 bytes. -/
private theorem parse_f64_store_f64 (m : Mem) (b o : Nat) (blk : Block)
    (hm : m b = some blk) (v : Nat) (h : o + 8 ≤ blk.length) :
    C.store m .f64 (.ptr b o) (.f64 v)
      = .ok (m.upd b (splice blk o (encodeLE 8 v))) := by
  have h' : o + (encodeLE 8 v).length ≤ blk.length := by
    rw [encodeLE_length]; exact h
  have hw := writeBytes_eq m b o blk hm (encodeLE 8 v) h'
  simpa [C.store] using hw

/-- `!(i32)v` for `v ∈ {0,1}`. -/
private theorem parse_f64_ev_lnot (lc : Locals) (m : Mem) (v : Nat)
    (h4 : lc 4 = some (.int IntTy.i32 v)) (hv : v = 0 ∨ v = 1) :
    EvE Gen.prog ⟨lc, m, false⟩ (.un .lnot ⟨32, true⟩ (.var 4))
      (boolVal (decide (v = 0))) :=
  evLnotI32ZeroOne lc m (.var 4) v hv (EvE.var h4)

/-- `s + offsetof(exp_mag)` = scratch pointer at byte 3056. -/
private theorem parse_f64_ev_field3056 (lc : Locals) (m : Mem) (sp : Nat) (blk : Block)
    (h3 : lc 3 = some (.ptr sp 0)) (hm : m sp = some blk) (hlen : 3056 ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 3) 3056) (.ptr sp 3056) := by
  refine EvE.field (EvE.var h3) ?_
  simp [ptrAddN, hm, show 0 + 3056 ≤ blk.length by omega]

/-- Loading the u64 bits word at scratch offset 3056. -/
private theorem parse_f64_ev_load_u64 (lc : Locals) (m : Mem) (sp : Nat) (blk : Block)
    (bits : Nat) (h3 : lc 3 = some (.ptr sp 0)) (hm : m sp = some blk)
    (hlen : blk.length = 3064)
    (hbytes : List.take 8 (List.drop 3056 blk) = encodeLE 8 bits) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.load (.int ⟨64, false⟩) (.field (.var 3) 3056))
      (.int IntTy.u64 (bits % 256 ^ 8)) := by
  have hf : EvE Gen.prog ⟨lc, m, false⟩ (.field (.var 3) 3056) (.ptr sp 3056) :=
    parse_f64_ev_field3056 lc m sp blk h3 hm (by omega)
  have hload : C.load m (.int ⟨64, false⟩) (.ptr sp 3056)
      = .ok (.int IntTy.u64 (bits % 256 ^ 8)) := by
    have h3056 : 3056 + 8 ≤ blk.length := by omega
    have hread : readBytes m sp 3056 8 = .ok (encodeLE 8 bits) := by
      unfold readBytes
      simp [hm, h3056, hbytes]
    have hsize : Ty.size (.int ⟨64, false⟩) = 8 := rfl
    simp only [C.load, hsize, hread, Res.bind_eq, Res.bind_ok, decodeLE_encodeLE]
    rfl
  exact EvE.load hf hload

/-- The value expression `f64FromBits(*(u64 *)(s + 3056))`. -/
private theorem parse_f64_ev_store_value (lc : Locals) (m : Mem) (sp : Nat) (blk : Block)
    (bits : Nat) (h3 : lc 3 = some (.ptr sp 0)) (hm : m sp = some blk)
    (hlen : blk.length = 3064)
    (hbytes : List.take 8 (List.drop 3056 blk) = encodeLE 8 bits)
    (hbits : bits < 2 ^ 64) :
    EvE Gen.prog ⟨lc, m, false⟩
      (.f64FromBits (.load (.int ⟨64, false⟩) (.field (.var 3) 3056)))
      (.f64 bits) := by
  have h256 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  have hld := parse_f64_ev_load_u64 lc m sp blk bits h3 hm hlen hbytes
  have hmod : bits % 256 ^ 8 = bits := by
    rw [h256]; exact Nat.mod_eq_of_lt hbits
  have hld' : EvE Gen.prog ⟨lc, m, false⟩
      (.load (.int ⟨64, false⟩) (.field (.var 3) 3056))
      (.int IntTy.u64 bits) := by
    simpa [hmod] using hld
  have hfb := EvE.f64FromBits hld' rfl
  simpa [Nat.mod_eq_of_lt hbits] using hfb

/-- The final store `*out = f64FromBits(bits)`. -/
private theorem parse_f64_store_exs (lc : Locals) (m : Mem) (sp : Nat) (blk : Block)
    (ob oo : Nat) (oblk : Block) (bits : Nat)
    (h2 : lc 2 = some (.ptr ob oo)) (h3 : lc 3 = some (.ptr sp 0))
    (hms : m sp = some blk) (hlen : blk.length = 3064)
    (hmo : m ob = some oblk) (hoo : oo + 8 ≤ oblk.length)
    (hbytes : List.take 8 (List.drop 3056 blk) = encodeLE 8 bits)
    (hbits : bits < 2 ^ 64) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.store .f64 (.var 2) (.f64FromBits (.load (.int ⟨64, false⟩) (.field (.var 3) 3056))))
      .normal
      ⟨lc, m.upd ob (splice oblk oo (encodeLE 8 bits)), false⟩ := by
  have hval := parse_f64_ev_store_value lc m sp blk bits h3 hms hlen hbytes hbits
  have haddr : EvE Gen.prog ⟨lc, m, false⟩ (.var 2) (.ptr ob oo) := EvE.var h2
  have hstore := parse_f64_store_f64 m ob oo oblk hmo bits hoo
  simpa using ExS.store (p := Gen.prog) haddr hval rfl hstore

/-! ## Statement-level call glue -/

/-- Lift the scan body execution to the statement-level call `(void)scan(...)`. -/
private theorem parse_f64_call_scan_exs
    (lc : Locals) (m : Mem) (pb o e sp : Nat) (l' : Locals) (m' : Mem) (v : Nat)
    (h0 : lc 0 = some (.ptr pb o)) (h1 : lc 1 = some (.ptr pb e))
    (h3 : lc 3 = some (.ptr sp 0))
    (hbody : ExS Gen.prog
      ⟨frameLocals Gen.tg3json__f64_scan.params [.ptr pb o, .ptr pb e, .ptr sp 0], m, false⟩
      Gen.tg3json__f64_scan.body (.ret (some (.int IntTy.i32 v))) ⟨l', m', false⟩) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.call (some 4) 97 [.var 0, .var 1, .var 3]) .normal
      ⟨lc.upd 4 (.int IntTy.i32 v), m', false⟩ := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩
      ([.var 0, .var 1, .var 3] : List Expr)
      [.ptr pb o, .ptr pb e, .ptr sp 0] :=
    EvArgs.cons (EvE.var h0)
      (EvArgs.cons (EvE.var h1) (EvArgs.cons (EvE.var h3) EvArgs.nil))
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩)
    (d := 4) (f := 97) (args := [.var 0, .var 1, .var 3])
    (vs := [.ptr pb o, .ptr pb e, .ptr sp 0])
    (fn := Gen.tg3json__f64_scan) (v := .int IntTy.i32 v)
    (s' := ⟨l', m', false⟩) hargs rfl rfl hbody
  simpa using hcall

/-- Lift the rounding body execution to the statement-level call `(void)round(...)`. -/
private theorem parse_f64_call_round_exs
    (lc : Locals) (m : Mem) (sp : Nat) (l' : Locals) (m' : Mem) (v : Nat)
    (h3 : lc 3 = some (.ptr sp 0))
    (hfield : ptrAddN m (.ptr sp 0) 3056 = .ok (.ptr sp 3056))
    (hbody : ExS Gen.prog
      ⟨frameLocals Gen.tg3json__f64_round.params [.ptr sp 0, .ptr sp 3056], m, false⟩
      Gen.tg3json__f64_round.body (.ret (some (.int IntTy.i32 v))) ⟨l', m', false⟩) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.call (some 4) 99 [.var 3, .field (.var 3) 3056]) .normal
      ⟨lc.upd 4 (.int IntTy.i32 v), m', false⟩ := by
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩
      ([.var 3, .field (.var 3) 3056] : List Expr)
      [.ptr sp 0, .ptr sp 3056] :=
    EvArgs.cons (EvE.var h3)
      (EvArgs.cons (EvE.field (EvE.var h3) hfield) EvArgs.nil)
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩)
    (d := 4) (f := 99) (args := [.var 3, .field (.var 3) 3056])
    (vs := [.ptr sp 0, .ptr sp 3056])
    (fn := Gen.tg3json__f64_round) (v := .int IntTy.i32 v)
    (s' := ⟨l', m', false⟩) hargs rfl rfl hbody
  simpa using hcall

/-- On scan failure, the scratch block keeps its original 3064-byte length. -/
private theorem parse_f64_scan_fail_len
    {lc : Locals} {m : Mem} {sp : Nat} {sblk : Block} {l' : Locals} {blk' : Block}
    (hmS : m sp = some sblk) (hlen : sblk.length = F64ScratchSize)
    (hbody : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__f64_scan.body
      (.ret (some (.int IntTy.i32 0))) ⟨l', m.upd sp blk', false⟩) :
    blk'.length = F64ScratchSize := by
  obtain ⟨blk1, h1, hlen1⟩ := exs_exists_len scanBody_storeOnly hbody sp sblk hmS
  dsimp only at h1
  have hsame : (m.upd sp blk') sp = some blk' := by simp
  rw [hsame] at h1
  injection h1 with hbeq
  rw [hbeq, hlen1, hlen]

/-- Thin extraction of the scan refinement's outcome, independent of any
    auxiliary local-equality fields the scan theorem also reports. -/
private theorem parse_f64_scan_contract
    (lc : Locals) (m : Mem) (pb sp o e : Nat) (pblk sblk : Block)
    (h0 : lc 0 = some (.ptr pb o)) (h1 : lc 1 = some (.ptr pb e))
    (h2 : lc 2 = some (.ptr sp 0))
    (hmP : m pb = some pblk) (hmS : m sp = some sblk)
    (hspne : sp ≠ pb) (ho : o ≤ e) (he : e ≤ pblk.length)
    (hlen : sblk.length = F64ScratchSize)
    (hspan : e - o ≤ 9223372036854775807) :
    match parseNumber (List.take (e - o) (List.drop o pblk)) with
    | some (n, []) =>
      ∃ l' blk' S,
        ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__f64_scan.body
          (.ret (some (.int IntTy.i32 1))) ⟨l', m.upd sp blk', false⟩ ∧
        blk'.length = F64ScratchSize ∧ F64ScratchAt blk' S ∧ ScanOf S n
    | _ =>
      ∃ l' blk',
        ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__f64_scan.body
          (.ret (some (.int IntTy.i32 0))) ⟨l', m.upd sp blk', false⟩ ∧
        blk'.length = F64ScratchSize := by
  have h := f64_scan_correct lc m pb sp o e pblk sblk
    h0 h1 h2 hmP hmS hspne ho he hlen hspan
  dsimp only at h
  cases hp : parseNumber (List.take (e - o) (List.drop o pblk)) with
  | none =>
    simp only [hp] at h ⊢
    obtain ⟨l', blk', hbody, _hl', _hmem⟩ := h
    refine ⟨l', blk', hbody, ?_⟩
    exact parse_f64_scan_fail_len hmS hlen hbody
  | some nr =>
    obtain ⟨n, rest⟩ := nr
    cases rest with
    | nil =>
      simp only [hp] at h ⊢
      obtain ⟨l', blk', S, hbody, _hl', hscr, hscanof, _hmem⟩ := h
      exact ⟨l', blk', S, hbody, hscr.hlen, hscr, hscanof⟩
    | cons c cs =>
      simp only [hp] at h ⊢
      obtain ⟨l', blk', hbody, _hl', _hmem⟩ := h
      refine ⟨l', blk', hbody, ?_⟩
      exact parse_f64_scan_fail_len hmS hlen hbody

/-! ## Specification glue -/

private theorem parse_f64_takeDigits_fst_le (input : Bytes) :
    (takeDigits input).1.length ≤ input.length := by
  have h := congrArg List.length (takeDigits_append input)
  simp only [List.length_append] at h
  omega

private theorem parse_f64_leadingZerosBytes_le : ∀ (bs : Bytes),
    leadingZerosBytes bs ≤ bs.length
  | [] => by simp [leadingZerosBytes]
  | b :: bs => by
    unfold leadingZerosBytes
    split
    · simp only [List.length_cons]
      have ih := parse_f64_leadingZerosBytes_le bs
      omega
    · simp

private theorem parse_f64_fracAfter_le {rest : Bytes} {frac : Option Bytes}
    {sgn : Option Bool} {ed : Option Bytes} {r : Bytes}
    (h : fracAfter rest = some (frac, sgn, ed, r)) :
    (frac.getD []).length ≤ rest.length := by
  unfold fracAfter at h
  split at h
  · cases h
  · rename_i hne
    cases he : parseExp (takeDigits rest).2 with
    | none => rw [he] at h; cases h
    | some p =>
      rcases p with ⟨s2, e2, r2⟩
      rw [he] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hf, -, -, -⟩ := h
      subst hf
      simp only [Option.getD_some]
      exact parse_f64_takeDigits_fst_le rest

private theorem parse_f64_fracExp_frac_le {input : Bytes} {frac : Option Bytes}
    {sgn : Option Bool} {ed : Option Bytes} {r : Bytes}
    (h : parseFracExp input = some (frac, sgn, ed, r)) :
    (frac.getD []).length ≤ input.length := by
  cases input with
  | nil =>
    unfold parseFracExp at h
    simp only [parseExp] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hf, -, -, -⟩ := h
    subst hf
    simp
  | cons b bs =>
    by_cases hb : b = 0x2E
    · subst hb
      unfold parseFracExp at h
      have := parse_f64_fracAfter_le h
      simp only [List.length_cons]
      omega
    · simp [parseFracExp, hb] at h
      cases he : parseExp (b :: bs) with
      | none => rw [he] at h; cases h
      | some p =>
        rcases p with ⟨s2, e2, r2⟩
        rw [he] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hf, -, -, -⟩ := h
        subst hf
        simp

private theorem parse_f64_numAfter_bounds {neg : Bool} {r : Bytes} {n : NumberLexeme} {rest : Bytes}
    (h : numAfter neg r = some (n, rest)) :
    n.intDigits.length ≤ r.length ∧
    n.intDigits.length + (n.fracDigits.getD []).length ≤ r.length := by
  cases r with
  | nil => simp [numAfter] at h
  | cons b bs =>
    simp only [numAfter] at h
    by_cases hb0 : b = 0x30
    · rw [if_pos hb0] at h
      cases hf : parseFracExp bs with
      | none => rw [hf] at h; cases h
      | some p =>
        rcases p with ⟨frac, sgn, ed, rest2⟩
        rw [hf] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hn, hr⟩ := h
        subst hn
        have hfrac := parse_f64_fracExp_frac_le hf
        simp only [List.length_cons]
        constructor
        · simp
        · simp only [List.length_nil]
          omega
    · rw [if_neg hb0] at h
      by_cases hdig : isDigit b = true
      · rw [if_pos hdig] at h
        cases hf : parseFracExp (takeDigits bs).2 with
        | none => rw [hf] at h; cases h
        | some p =>
          rcases p with ⟨frac, sgn, ed, rest2⟩
          rw [hf] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨hn, hr⟩ := h
          subst hn
          have hfrac := parse_f64_fracExp_frac_le hf
          have htake := parse_f64_takeDigits_fst_le bs
          have happ := congrArg List.length (takeDigits_append bs)
          simp only [List.length_append] at happ
          simp only [List.length_cons, Option.getD_some]
          constructor <;> omega
      · rw [if_neg hdig] at h; cases h

private theorem parse_f64_parseNumber_bounds {input : Bytes} {n : NumberLexeme} {rest : Bytes}
    (h : parseNumber input = some (n, rest)) :
    n.intDigits.length ≤ input.length ∧
    n.intDigits.length + (n.fracDigits.getD []).length ≤ input.length ∧
    n.leadZerosOf ≤ input.length := by
  have hnum : n.intDigits.length ≤ input.length ∧
      n.intDigits.length + (n.fracDigits.getD []).length ≤ input.length := by
    cases input with
    | nil => simp [parseNumber, numAfter] at h
    | cons b bs =>
      by_cases hb : b = 0x2D
      · subst hb
        simp only [parseNumber] at h
        have hbnd := parse_f64_numAfter_bounds h
        simp only [List.length_cons]
        omega
      · have hp : parseNumber (b :: bs) = numAfter false (b :: bs) := by
          simp [parseNumber, hb]
        rw [hp] at h
        exact parse_f64_numAfter_bounds h
  obtain ⟨hint, htot⟩ := hnum
  refine ⟨hint, htot, ?_⟩
  unfold NumberLexeme.leadZerosOf
  by_cases h0 : n.intDigits = [0x30]
  · rw [if_pos h0]
    have hint1 : n.intDigits.length = 1 := by rw [h0]; rfl
    have hlz := parse_f64_leadingZerosBytes_le (n.fracDigits.getD [])
    omega
  · rw [if_neg h0]
    omega

private theorem parse_f64_spec_of_parseNumber {input : Bytes} {n : NumberLexeme}
    (h : parseNumber input = some (n, [])) :
    parseF64Spec input = roundLexemeSpec n := by
  simp [parseF64Spec, roundLexemeSpec, h]

private theorem parse_f64_spec_none_of_parseNumber {input : Bytes}
    (h : parseNumber input = none) : parseF64Spec input = none := by
  simp [parseF64Spec, h]

private theorem parse_f64_spec_none_of_rest {input : Bytes} {n : NumberLexeme}
    {rest : Bytes} (h : parseNumber input = some (n, rest)) (hne : rest ≠ []) :
    parseF64Spec input = none := by
  cases rest with
  | nil => exact absurd rfl hne
  | cons c cs => simp [parseF64Spec, h]

private theorem parse_f64_roundLexemeSpec_finite {n : NumberLexeme} {x : Binary64}
    (h : roundLexemeSpec n = some x) : x.Finite := by
  unfold roundLexemeSpec at h
  by_cases hm : n.mantissa = 0
  · rw [if_pos hm] at h
    injection h with hx
    subst hx
    constructor
    · change 0 < 2047
      decide
    · change 0 < 2 ^ 52
      exact Nat.pow_pos (by decide : 0 < 2)
  · rw [if_neg hm] at h
    exact (roundToBinary64_some h).1.1

private theorem parse_f64_roundLexemeBits_some {n : NumberLexeme} {x : Binary64}
    (h : roundLexemeSpec n = some x) :
    roundLexemeBits n = some (b64Bits x) := by
  simp [roundLexemeBits, h]

/-! ## Wrapper body decomposition -/

private theorem parse_f64_body_eq :
    Gen.tg3json__parse_f64_c.body =
      .seq (.call (some 4) 97 [.var 0, .var 1, .var 3])
        (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 4))
            (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip)
          (.seq (.call (some 4) 99 [.var 3, .field (.var 3) 3056])
            (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 4))
                (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip)
              (.seq (.store .f64 (.var 2)
                  (.f64FromBits (.load (.int ⟨64, false⟩) (.field (.var 3) 3056))))
                (.ret (some (.const (.int ⟨32, true⟩ 1)))))))) := rfl

private theorem parse_f64_ret0_exs (lc : Locals) (m : Mem) :
    ExS Gen.prog ⟨lc, m, false⟩ (.ret (some (.const (.int ⟨32, true⟩ 0))))
      (.ret (some (.int IntTy.i32 0))) ⟨lc, m, false⟩ :=
  ExS.ret (p := Gen.prog) (EvE.const _)

private theorem parse_f64_ret1_exs (lc : Locals) (m : Mem) :
    ExS Gen.prog ⟨lc, m, false⟩ (.ret (some (.const (.int ⟨32, true⟩ 1))))
      (.ret (some (.int IntTy.i32 1))) ⟨lc, m, false⟩ :=
  ExS.ret (p := Gen.prog) (EvE.const _)

/-! ## Main wrapper correctness -/

/-- **`tg3json__parse_f64_c` refines `Json.parseF64Spec`.** Given a span
    `[o,e)` in input block `pb` (at most `INT64_MAX` bytes), an 8-byte writable
    output block `ob` at offset `oo`, and a 3064-byte scratch block `sp`
    pairwise distinct from input/output: the call is UB-free and terminates;
    it returns 1 (having stored the IEEE-754 bits of the finite value) exactly
    when `parseF64Spec` accepts the whole span, and otherwise returns 0 leaving
    `*out` and all non-scratch memory unchanged. -/
theorem parse_f64_c_correct
    (lc : Locals) (m : Mem)
    (pb o e : Nat) (pblk : Block)
    (sp : Nat) (sblk : Block)
    (ob oo : Nat) (oblk : Block)
    (h0 : lc 0 = some (.ptr pb o)) (h1 : lc 1 = some (.ptr pb e))
    (h2 : lc 2 = some (.ptr ob oo)) (h3 : lc 3 = some (.ptr sp 0))
    (hmP : m pb = some pblk) (hmS : m sp = some sblk) (hmO : m ob = some oblk)
    (hspb : sp ≠ pb) (hsob : sp ≠ ob) (hpbo : pb ≠ ob)
    (ho : o ≤ e) (hspan : e - o ≤ 9223372036854775807)
    (he : e ≤ pblk.length) (hoo : oo + 8 ≤ oblk.length)
    (hlen : sblk.length = 3064) :
    let span := List.take (e - o) (List.drop o pblk)
    match parseF64Spec span with
    | some x =>
      ∃ lc' m' blk',
        ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_f64_c.body
          (.ret (some (.int IntTy.i32 1))) ⟨lc', m', false⟩ ∧
        m' ob = some (splice oblk oo (encodeLE 8 (b64Bits x))) ∧
        m' sp = some blk' ∧ blk'.length = 3064 ∧
        m' pb = some pblk ∧
        (∀ b, b ≠ sp → b ≠ ob → m' b = m b)
    | none =>
      ∃ lc' m' blk',
        ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_f64_c.body
          (.ret (some (.int IntTy.i32 0))) ⟨lc', m', false⟩ ∧
        m' ob = some oblk ∧
        m' sp = some blk' ∧ blk'.length = 3064 ∧
        m' pb = some pblk ∧
        (∀ b, b ≠ sp → m' b = m b) := by
  let span := List.take (e - o) (List.drop o pblk)
  change (match parseF64Spec span with
    | some x =>
      ∃ lc' m' blk',
        ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_f64_c.body
          (.ret (some (.int IntTy.i32 1))) ⟨lc', m', false⟩ ∧
        m' ob = some (splice oblk oo (encodeLE 8 (b64Bits x))) ∧
        m' sp = some blk' ∧ blk'.length = 3064 ∧
        m' pb = some pblk ∧
        (∀ b, b ≠ sp → b ≠ ob → m' b = m b)
    | none =>
      ∃ lc' m' blk',
        ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json__parse_f64_c.body
          (.ret (some (.int IntTy.i32 0))) ⟨lc', m', false⟩ ∧
        m' ob = some oblk ∧
        m' sp = some blk' ∧ blk'.length = 3064 ∧
        m' pb = some pblk ∧
        (∀ b, b ≠ sp → m' b = m b))
  have hspanLen : span.length = e - o := by
    have h1 : span = List.take (e - o) (List.drop o pblk) := rfl
    rw [h1, List.length_take, List.length_drop]
    rw [Nat.min_eq_left (by omega : e - o ≤ pblk.length - o)]
  -- Scan frame setup.
  let lcFscan := frameLocals Gen.tg3json__f64_scan.params
    [.ptr pb o, .ptr pb e, .ptr sp 0]
  have hs0 : lcFscan 0 = some (.ptr pb o) := rfl
  have hs1 : lcFscan 1 = some (.ptr pb e) := rfl
  have hs2 : lcFscan 2 = some (.ptr sp 0) := rfl
  have hscanAll := parse_f64_scan_contract lcFscan m pb sp o e pblk sblk
    hs0 hs1 hs2 hmP hmS hspb ho he hlen hspan
  cases hp : parseNumber (List.take (e - o) (List.drop o pblk)) with
  | none =>
    rw [parse_f64_spec_none_of_parseNumber hp]
    simp only [hp] at hscanAll
    obtain ⟨l', blk', hbodyScan, hscanLen⟩ := hscanAll
    have hcallScan := parse_f64_call_scan_exs lc m pb o e sp l'
      (m.upd sp blk') 0 h0 h1 h3 hbodyScan
    let lc0 := lc.upd 4 (.int IntTy.i32 0)
    let mFinal := m.upd sp blk'
    have h4 : lc0 4 = some (.int IntTy.i32 0) := by simp [lc0]
    have hcond : EvE Gen.prog ⟨lc0, mFinal, false⟩
        (.un .lnot ⟨32, true⟩ (.var 4)) (boolVal true) := by
      have h := parse_f64_ev_lnot lc0 mFinal 0 h4 (Or.inl rfl)
      simpa using h
    have hite : ExS Gen.prog ⟨lc0, mFinal, false⟩
        (.ite (.un .lnot ⟨32, true⟩ (.var 4))
          (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip)
        (.ret (some (.int IntTy.i32 0))) ⟨lc0, mFinal, false⟩ :=
      ExS.ite (bc := true) hcond (truthy_boolVal true)
        (parse_f64_ret0_exs lc0 mFinal)
    have hbody : ExS Gen.prog ⟨lc, m, false⟩
        Gen.tg3json__parse_f64_c.body
        (.ret (some (.int IntTy.i32 0))) ⟨lc0, mFinal, false⟩ := by
      rw [parse_f64_body_eq]
      exact ExS.seq hcallScan (ExS.seq_ret hite)
    refine ⟨lc0, mFinal, blk', hbody, ?_, ?_, ?_, ?_, ?_⟩
    · simp [mFinal, Mem.upd, Ne.symm hsob, hmO]
    · simp [mFinal]
    · simpa [F64ScratchSize] using hscanLen
    · simp [mFinal, Mem.upd, Ne.symm hspb, hmP]
    · intro b hb
      simp [mFinal, Mem.upd, hb]
  | some nr =>
    obtain ⟨n, rest⟩ := nr
    cases rest with
    | nil =>
      have hspec := parse_f64_spec_of_parseNumber (input := span) (n := n) hp
      rw [hspec]
      simp only [hp] at hscanAll
      obtain ⟨l', blk', S, hbodyScan, hscanLen, hscr, hscanof⟩ := hscanAll
      have hcallScan := parse_f64_call_scan_exs lc m pb o e sp l'
        (m.upd sp blk') 1 h0 h1 h3 hbodyScan
      let lcS1 := lc.upd 4 (.int IntTy.i32 1)
      let m1 := m.upd sp blk'
      let s1 : State := ⟨lcS1, m1, false⟩
      have h4_1 : lcS1 4 = some (.int IntTy.i32 1) := by simp [lcS1]
      have hcond1 : EvE Gen.prog s1 (.un .lnot ⟨32, true⟩ (.var 4)) (boolVal false) := by
        have h := parse_f64_ev_lnot lcS1 m1 1 h4_1 (Or.inr rfl)
        simpa [s1] using h
      have hite1 : ExS Gen.prog s1
          (.ite (.un .lnot ⟨32, true⟩ (.var 4))
            (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip)
          .normal s1 :=
        ExS.ite (bc := false) hcond1 (truthy_boolVal false) ExS.skip
      have hm1sp : m1 sp = some blk' := by simp [m1]
      have hblkLen : blk'.length = 3064 := by simpa [F64ScratchSize] using hscanLen
      have hfield : ptrAddN m1 (.ptr sp 0) 3056 = .ok (.ptr sp 3056) := by
        simp [ptrAddN, hm1sp, show 0 + 3056 ≤ blk'.length by omega]
      let lcFround := frameLocals Gen.tg3json__f64_round.params [.ptr sp 0, .ptr sp 3056]
      have hr0 : lcFround 0 = some (.ptr sp 0) := rfl
      have hr1 : lcFround 1 = some (.ptr sp 3056) := rfl
      have hwf : n.WellFormed := parseNumber_wellFormed hp
      have hbounds := parse_f64_parseNumber_bounds hp
      obtain ⟨hintLe, _htotLe, hleadLe⟩ := hbounds
      have hintLt : n.intDigits.length < 2 ^ 63 := by
        have hle : n.intDigits.length ≤ 9223372036854775807 := by
          calc n.intDigits.length ≤ span.length := hintLe
            _ = e - o := hspanLen
            _ ≤ 9223372036854775807 := hspan
        have hlim : (9223372036854775807 : Nat) < 2 ^ 63 := by decide
        omega
      have hleadLt : n.leadZerosOf < 2 ^ 63 := by
        have hle : n.leadZerosOf ≤ 9223372036854775807 := by
          calc n.leadZerosOf ≤ span.length := hleadLe
            _ = e - o := hspanLen
            _ ≤ 9223372036854775807 := hspan
        have hlim : (9223372036854775807 : Nat) < 2 ^ 63 := by decide
        omega
      obtain ⟨lcR, mR, blkR, hbodyRound, hmRsp, hmRlen, hmRonly, hbitsRel⟩ :=
        tg3json__f64_round_correct lcFround m1 false sp blk' S n
          hr0 hr1 hm1sp hscr hscanof hwf hintLt hleadLt rfl
      have hcallRound := parse_f64_call_round_exs (lc := lcS1) (m := m1)
        (sp := sp) (l' := lcR) (m' := mR)
        (v := if (roundLexemeSpec n).isSome then 1 else 0)
        (by simpa [lcS1] using h3) hfield hbodyRound
      have hm1ob : m1 ob = some oblk := by
        simp [m1, Mem.upd, Ne.symm hsob, hmO]
      have hm1pb : m1 pb = some pblk := by
        simp [m1, Mem.upd, Ne.symm hspb, hmP]
      have hmRob : mR ob = some oblk := by
        rw [hmRonly ob (Ne.symm hsob)]; exact hm1ob
      have hmRpb : mR pb = some pblk := by
        rw [hmRonly pb (Ne.symm hspb)]; exact hm1pb
      cases hrs : roundLexemeSpec n with
      | some x =>
        dsimp only
        have hcallRound1 : ExS Gen.prog s1
            (.call (some 4) 99 [.var 3, .field (.var 3) 3056]) .normal
            ⟨lcS1.upd 4 (.int IntTy.i32 1), mR, false⟩ := by
          simpa [hrs] using hcallRound
        let lc2 := lcS1.upd 4 (.int IntTy.i32 1)
        let s2 : State := ⟨lc2, mR, false⟩
        have h4_2 : lc2 4 = some (.int IntTy.i32 1) := by simp [lc2]
        have hcond2 : EvE Gen.prog s2 (.un .lnot ⟨32, true⟩ (.var 4)) (boolVal false) := by
          have h := parse_f64_ev_lnot lc2 mR 1 h4_2 (Or.inr rfl)
          simpa [s2] using h
        have hite2 : ExS Gen.prog s2
            (.ite (.un .lnot ⟨32, true⟩ (.var 4))
              (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip)
            .normal s2 :=
          ExS.ite (bc := false) hcond2 (truthy_boolVal false) ExS.skip
        have h2s2 : lc2 2 = some (.ptr ob oo) := by
          simp [lc2, lcS1, Locals.upd, h2]
        have h3s2 : lc2 3 = some (.ptr sp 0) := by
          simp [lc2, lcS1, Locals.upd, h3]
        have hbitsSome : roundLexemeBits n = some (b64Bits x) :=
          parse_f64_roundLexemeBits_some hrs
        have hbytes : List.take 8 (List.drop 3056 blkR) = encodeLE 8 (b64Bits x) := by
          rw [hbitsSome] at hbitsRel
          exact hbitsRel
        have hbitsLt : b64Bits x < 2 ^ 64 :=
          b64Bits_lt (parse_f64_roundLexemeSpec_finite hrs)
        have hstore := parse_f64_store_exs (lc := lc2) (m := mR)
          (sp := sp) (blk := blkR) (ob := ob) (oo := oo) (oblk := oblk)
          (bits := b64Bits x) h2s2 h3s2 hmRsp
          (by simpa [F64ScratchSize] using hmRlen) hmRob hoo hbytes hbitsLt
        let mFinal := mR.upd ob (splice oblk oo (encodeLE 8 (b64Bits x)))
        have hret1 := parse_f64_ret1_exs lc2 mFinal
        have hbody : ExS Gen.prog ⟨lc, m, false⟩
            Gen.tg3json__parse_f64_c.body
            (.ret (some (.int IntTy.i32 1))) ⟨lc2, mFinal, false⟩ := by
          rw [parse_f64_body_eq]
          refine ExS.seq hcallScan ?_
          refine ExS.seq hite1 ?_
          refine ExS.seq hcallRound1 ?_
          refine ExS.seq hite2 ?_
          exact ExS.seq hstore hret1
        refine ⟨lc2, mFinal, blkR, hbody, ?_, ?_, ?_, ?_, ?_⟩
        · simp [mFinal]
        · simp [mFinal, Mem.upd, hsob, hmRsp]
        · simpa [F64ScratchSize] using hmRlen
        · simp [mFinal, Mem.upd, hpbo, hmRpb]
        · intro b hbsp hbob
          have e1 : mFinal b = mR b := by simp [mFinal, Mem.upd, hbob]
          have e2 : mR b = m1 b := hmRonly b hbsp
          have e3 : m1 b = m b := by simp [m1, Mem.upd, hbsp]
          rw [e1, e2, e3]
      | none =>
        dsimp only
        have hcallRound0 : ExS Gen.prog s1
            (.call (some 4) 99 [.var 3, .field (.var 3) 3056]) .normal
            ⟨lcS1.upd 4 (.int IntTy.i32 0), mR, false⟩ := by
          simpa [hrs] using hcallRound
        let lc0 := lcS1.upd 4 (.int IntTy.i32 0)
        let s2 : State := ⟨lc0, mR, false⟩
        have h4_0 : lc0 4 = some (.int IntTy.i32 0) := by simp [lc0]
        have hcond2 : EvE Gen.prog s2 (.un .lnot ⟨32, true⟩ (.var 4)) (boolVal true) := by
          have h := parse_f64_ev_lnot lc0 mR 0 h4_0 (Or.inl rfl)
          simpa [s2] using h
        have hite2 : ExS Gen.prog s2
            (.ite (.un .lnot ⟨32, true⟩ (.var 4))
              (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip)
            (.ret (some (.int IntTy.i32 0))) s2 :=
          ExS.ite (bc := true) hcond2 (truthy_boolVal true)
            (parse_f64_ret0_exs lc0 mR)
        have hbody : ExS Gen.prog ⟨lc, m, false⟩
            Gen.tg3json__parse_f64_c.body
            (.ret (some (.int IntTy.i32 0))) ⟨lc0, mR, false⟩ := by
          rw [parse_f64_body_eq]
          refine ExS.seq hcallScan ?_
          refine ExS.seq hite1 ?_
          refine ExS.seq hcallRound0 ?_
          exact ExS.seq_ret hite2
        refine ⟨lc0, mR, blkR, hbody, ?_, ?_, ?_, ?_, ?_⟩
        · exact hmRob
        · exact hmRsp
        · simpa [F64ScratchSize] using hmRlen
        · exact hmRpb
        · intro b hbsp
          rw [hmRonly b hbsp]
          simp [m1, Mem.upd, hbsp]
    | cons c cs =>
      rw [parse_f64_spec_none_of_rest hp (by simp)]
      simp only [hp] at hscanAll
      obtain ⟨l', blk', hbodyScan, hscanLen⟩ := hscanAll
      have hcallScan := parse_f64_call_scan_exs lc m pb o e sp l'
        (m.upd sp blk') 0 h0 h1 h3 hbodyScan
      let lc0 := lc.upd 4 (.int IntTy.i32 0)
      let mFinal := m.upd sp blk'
      have h4 : lc0 4 = some (.int IntTy.i32 0) := by simp [lc0]
      have hcond : EvE Gen.prog ⟨lc0, mFinal, false⟩
          (.un .lnot ⟨32, true⟩ (.var 4)) (boolVal true) := by
        have h := parse_f64_ev_lnot lc0 mFinal 0 h4 (Or.inl rfl)
        simpa using h
      have hite : ExS Gen.prog ⟨lc0, mFinal, false⟩
          (.ite (.un .lnot ⟨32, true⟩ (.var 4))
            (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip)
          (.ret (some (.int IntTy.i32 0))) ⟨lc0, mFinal, false⟩ :=
        ExS.ite (bc := true) hcond (truthy_boolVal true)
          (parse_f64_ret0_exs lc0 mFinal)
      have hbody : ExS Gen.prog ⟨lc, m, false⟩
          Gen.tg3json__parse_f64_c.body
          (.ret (some (.int IntTy.i32 0))) ⟨lc0, mFinal, false⟩ := by
        rw [parse_f64_body_eq]
        exact ExS.seq hcallScan (ExS.seq_ret hite)
      refine ⟨lc0, mFinal, blk', hbody, ?_, ?_, ?_, ?_, ?_⟩
      · simp [mFinal, Mem.upd, Ne.symm hsob, hmO]
      · simp [mFinal]
      · simpa [F64ScratchSize] using hscanLen
      · simp [mFinal, Mem.upd, Ne.symm hspb, hmP]
      · intro b hb
        simp [mFinal, Mem.upd, hb]

end GlTF.C.Proofs
