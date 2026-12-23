/-
  Callbacks: what `extStep` does when the program keeps its side of the
  contract. Each lemma holds for every script, so for every callback that
  keeps the caller's side.
-/
import GlTF.C.Logic
import GlTF.C.Splice
import GlTF.C.Alloc
import GlTF.C.Lemmas

namespace GlTF.C
open GlTF GlTF.C.Alloc
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {p : Prog} {s : State}

theorem ExS.ext {k : ExtCall} {dst : Option Nat} {args : List Expr} {vs : List Val} {v : Val} {m' : Mem}
    (ha : EvArgs p s args vs) (hro : s.ro = false) (hx : extStep k s.mem vs = .ok (v, m')) :
    ExS p s (.ext k dst args) .normal
      { s with mem := m', locals := match dst with | some d => s.locals.upd d v | none => s.locals } := by
  obtain ⟨K1, h1⟩ := ha
  refine ⟨K1 + 1, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hn : K1 ≤ n := by omega
  simp only [execStmt, h1 n hn, Res.bind_eq, Res.bind_ok, hro, hx, guard, Bool.not_false, ite_true]
  cases dst <;> rfl

private theorem decodeLE_lt' : ∀ l : List UInt8, decodeLE l < 256 ^ l.length
  | [] => by simp [decodeLE]
  | b :: l => by
    have := decodeLE_lt' l
    have := b.toNat_lt
    simp only [decodeLE, List.length_cons, Nat.pow_succ]
    omega

theorem flat8_length (os : List Nat) : (os.flatMap (encodeLE 8)).length = 8 * os.length := by
  induction os with
  | nil => rfl
  | cons a os ih => simp [ih]; omega

theorem extMk_take4 (os : List Nat) (s : List UInt8) : (extMk os s).take 4 = encodeLE 4 os.length := by
  unfold extMk; rw [List.append_assoc, List.take_append_of_le_length (by simp)]
  exact List.take_of_length_le (by simp)

theorem extMk_count {os : List Nat} {s : List UInt8} (h : os.length < 4294967296) :
    decodeLE ((extMk os s).take 4) = os.length := by
  rw [extMk_take4, decodeLE_encodeLE]; omega

theorem extMk_head {os : List Nat} {s : List UInt8} (h : os.length < 4294967296) :
    extHead (extMk os s) = (encodeLE 4 os.length ++ os.flatMap (encodeLE 8)).length := by
  unfold extHead; rw [extMk_count h]; simp only [List.length_append, encodeLE_length, flat8_length]

theorem extMk_drop {os : List Nat} {s : List UInt8} (h : os.length < 4294967296) :
    (extMk os s).drop (extHead (extMk os s)) = s := by
  rw [extMk_head h]; exact List.drop_left

theorem extMk_take {os : List Nat} {s : List UInt8} (h : os.length < 4294967296) :
    (extMk os s).take (extHead (extMk os s)) = encodeLE 4 os.length ++ os.flatMap (encodeLE 8) := by
  rw [extMk_head h]; exact List.take_left

theorem scriptTake_length (s : List UInt8) (n : Nat) : (scriptTake s n).length = n := by
  simp only [scriptTake, List.length_append, List.length_take, List.length_replicate]; omega

/-- The contents of the next file that the script delivers. -/
def scriptData (s : List UInt8) : List UInt8 := (s.drop 5).take (decodeLE (scriptTake (s.drop 1) 4))

/-- The outputs of `read_file` at `(q, d)` and `(q, d + 8)`. -/
def outs (c : Block) (d : Nat) (pv nv : List UInt8) : Block := splice (splice c d pv) (d + 8) nv

theorem extStep_read {m : Mem} {os : List Nat} {s : List UInt8} {fb fo q d b o : Nat} {c pb path : Block} {t : IntTy}
    (hx : m extBlockId = some (extMk os s)) (hl : os.length < 4294967296)
    (hq : m q = some c) (hd : d + 16 ≤ c.length) (hqm : q ≠ allocMetaBlockId)
    (hb : m b = some pb) (hbl : o + path.length + 1 ≤ pb.length) (hp : (pb.drop o).take (path.length + 1) = path ++ [0]) :
    ∃ r m', extStep .readFile m [.ptr fb fo, .ptr q d, .ptr q (d + 8), .ptr b o, .int t path.length] = .ok (.int IntTy.i32 r, m') ∧
      r < 256 ∧
      ((∃ pv nv s', pv.length = 8 ∧ nv.length = 8 ∧ (r = 0 ∨ pv = encodeLE 8 0) ∧
          m' = (m.upd q (outs c d pv nv)).upd extBlockId (extMk os s') ∧ ∃ k, s' = s.drop k) ∨
       (r ≠ 0 ∧ ∃ id m1 data s', allocStep m data.length = .ok (some id, m1) ∧ data = scriptData s ∧ data.length < 4294967296 ∧
          os.length + 1 < 4294967296 ∧
          m' = ((m1.upd id data).upd q (outs c d (encodeLE 8 (ptrPack (.ptr id 0))) (encodeLE 8 data.length))).upd
            extBlockId (extMk (id :: os) s') ∧ ∃ k, s' = s.drop k)) := by
  have hrd : readBytes m b o (path.length + 1) = .ok (path ++ [0]) := by
    simp only [readBytes, hb]; rw [if_pos (by omega), hp]
  have hpz : ((path ++ [0])[path.length]? == some (0 : UInt8)) = true := by simp
  have quiet : ∀ (pv nv s' : List UInt8), pv.length = 8 → nv.length = 8 →
      writeBytes m q d pv = .ok (m.upd q (splice c d pv)) ∧
      writeBytes (m.upd q (splice c d pv)) q (d + 8) nv = .ok (m.upd q (outs c d pv nv)) := fun pv nv s' h1 h2 => by
    refine ⟨writeBytes_eq _ _ _ _ hq _ (by omega), ?_⟩
    rw [writeBytes_eq _ _ _ (splice c d pv) (by simp [Mem.upd]) _ (by rw [splice_length _ _ _ (by omega)]; omega)]
    congr 1; funext x; by_cases h : x = q <;> simp [Mem.upd, h, outs]
  have fin0 : ∀ (r : Nat) (pv nv s' : List UInt8), pv.length = 8 → nv.length = 8 →
      extAnswer m (decide (4294967295 ≤ decodeLE ((extMk os s).take 4))) ((extMk os s).drop (extHead (extMk os s))) =
        .ok (r, pv, nv, m, none, s') →
      extStep .readFile m [.ptr fb fo, .ptr q d, .ptr q (d + 8), .ptr b o, .int t path.length] =
        .ok (.int IntTy.i32 r, (m.upd q (outs c d pv nv)).upd extBlockId (extMk os s')) := fun r pv nv s' h1 h2 h => by
    obtain ⟨w1, w2⟩ := quiet pv nv s' h1 h2
    simp only [extStep, hx, hrd, Res.bind_eq, Res.bind_ok, hpz, guard, ite_true, h, w1, w2]
    rw [extMk_take hl]; rfl
  rw [extMk_drop hl, extMk_count hl] at fin0
  by_cases t0 : (scriptTake s 1).headD 0 = 0
  · refine ⟨0, _, fin0 0 (scriptTake (s.drop 1) 8) (scriptTake (s.drop 9) 8) (s.drop 17) (scriptTake_length _ _) (scriptTake_length _ _) ?_,
      by decide, Or.inl ⟨_, _, _, scriptTake_length _ _, scriptTake_length _ _, Or.inl rfl, rfl, _, rfl⟩⟩
    simp only [extAnswer, t0]
  by_cases t1 : (scriptTake s 1).headD 0 = 1
  · refine ⟨1, _, fin0 1 (encodeLE 8 0) (scriptTake (s.drop 1) 8) (s.drop 9) (encodeLE_length _ _) (scriptTake_length _ _) ?_,
      by decide, Or.inl ⟨_, _, _, encodeLE_length _ _, scriptTake_length _ _, Or.inr rfl, rfl, _, rfl⟩⟩
    simp only [extAnswer, t1]
  have hA : ∀ full, extAnswer m full s =
      (match (if full then .ok (none, m) else allocStep m ((s.drop 5).take (decodeLE (scriptTake (s.drop 1) 4))).length) with
      | .ok (some id, m') => .ok (((scriptTake s 1).headD 0).toNat, encodeLE 8 (ptrPack (.ptr id 0)), encodeLE 8 ((s.drop 5).take (decodeLE (scriptTake (s.drop 1) 4))).length,
          m'.upd id ((s.drop 5).take (decodeLE (scriptTake (s.drop 1) 4))), some id, (s.drop 5).drop ((s.drop 5).take (decodeLE (scriptTake (s.drop 1) 4))).length)
      | _ => .ok (0, encodeLE 8 0, encodeLE 8 0, m, none, (s.drop 5).drop ((s.drop 5).take (decodeLE (scriptTake (s.drop 1) 4))).length)) := by
    intro full; unfold extAnswer; split
    · contradiction
    · contradiction
    · rfl
  generalize hdat : (s.drop 5).take (decodeLE (scriptTake (s.drop 1) 4)) = data at hA
  have hdl : data.length < 4294967296 := by
    have h1 := decodeLE_lt' (scriptTake (s.drop 1) 4)
    rw [scriptTake_length] at h1
    have : data.length ≤ decodeLE (scriptTake (s.drop 1) 4) := by rw [← hdat, List.length_take]; omega
    omega
  have none' : ∀ full, (∀ id m1, (if full = true then .ok (none, m) else allocStep m data.length) ≠ .ok (some id, m1)) →
      extAnswer m full s = .ok (0, encodeLE 8 0, encodeLE 8 0, m, none, (s.drop 5).drop data.length) := fun full h => by
    rw [hA]; split
    · rename_i id m1 e; exact absurd e (h _ _)
    · rfl
  by_cases hfull : 4294967295 ≤ os.length
  · refine ⟨0, _, fin0 0 _ _ _ (encodeLE_length _ _) (encodeLE_length _ _) (none' _ (by simp [hfull])), by decide,
      Or.inl ⟨_, _, _, encodeLE_length _ _, encodeLE_length _ _, Or.inl rfl, rfl, _, List.drop_drop ..⟩⟩
  cases hal : allocStep m data.length with
  | ok r =>
    obtain ⟨id, m1⟩ := r
    cases id with
    | none =>
      exact ⟨0, _, fin0 0 _ _ _ (encodeLE_length _ _) (encodeLE_length _ _) (none' _ (by simp [hfull, hal])), by decide,
        Or.inl ⟨_, _, _, encodeLE_length _ _, encodeLE_length _ _, Or.inl rfl, rfl, _, List.drop_drop ..⟩⟩
    | some id =>
      obtain ⟨hn, _, _⟩ := allocStep_success hal
      have hqi : q ≠ id := fun e => by rw [e, hn] at hq; cases hq
      have hq1 : (m1.upd id data) q = some c := by
        simp only [Mem.upd, if_neg hqi]; rw [allocStep_success_other hal hqm hqi]; exact hq
      refine ⟨((scriptTake s 1).headD 0).toNat, _, ?_, UInt8.toNat_lt _, Or.inr ⟨fun h => t0 (UInt8.toNat_inj.1 (by simpa using h)),
        id, m1, data, (s.drop 5).drop data.length, hal, hdat.symm, hdl, by omega, rfl, _, List.drop_drop ..⟩⟩
      have w1 := writeBytes_eq (m1.upd id data) q d c hq1 (encodeLE 8 (ptrPack (.ptr id 0))) (by simp; omega)
      have w2 := writeBytes_eq ((m1.upd id data).upd q (splice c d (encodeLE 8 (ptrPack (.ptr id 0))))) q (d + 8) _ (by simp [Mem.upd]; rfl)
        (encodeLE 8 data.length) (by rw [splice_length _ _ _ (by simp; omega)]; simp; omega)
      have e1 : extAnswer m (decide (4294967295 ≤ os.length)) s = _ := hA _
      simp only [hfull, decide_false, hal, Bool.false_eq_true, if_false] at e1
      simp only [extStep, hx, hrd, Res.bind_eq, Res.bind_ok, hpz, guard, ite_true, extMk_drop hl, extMk_count hl, hfull, decide_false, e1, w1, w2]
      rw [extMk_take hl]
      have e2 : (encodeLE 4 os.length ++ os.flatMap (encodeLE 8)).drop 4 = os.flatMap (encodeLE 8) :=
        List.drop_left' (encodeLE_length _ _)
      rw [e2]
      show Res.ok _ = Res.ok _
      congr 2
      funext x
      simp only [Mem.upd, outs, extMk, List.length_cons, List.flatMap_cons, List.append_assoc]
      split
      · rfl
      · split <;> rfl
  | ub => exact ⟨0, _, fin0 0 _ _ _ (encodeLE_length _ _) (encodeLE_length _ _) (none' _ (by simp [hfull, hal])), by decide,
      Or.inl ⟨_, _, _, encodeLE_length _ _, encodeLE_length _ _, Or.inl rfl, rfl, _, List.drop_drop ..⟩⟩
  | timeout => exact ⟨0, _, fin0 0 _ _ _ (encodeLE_length _ _) (encodeLE_length _ _) (none' _ (by simp [hfull, hal])), by decide,
      Or.inl ⟨_, _, _, encodeLE_length _ _, encodeLE_length _ _, Or.inl rfl, rfl, _, List.drop_drop ..⟩⟩

theorem extStep_free {m : Mem} {os : List Nat} {s : List UInt8} {fb fo b : Nat} {f : Block} {t : IntTy}
    (hx : m extBlockId = some (extMk (b :: os) s)) (hl : (b :: os).length < 4294967296)
    (hb : m b = some f) (hb64 : b < 18446744073709551616) (h1 : b ≠ allocMetaBlockId) (h2 : b ≠ extBlockId) :
    extStep .freeFile m [.ptr fb fo, .ptr b 0, .int t f.length] = .ok (.null, (m.erase b).upd extBlockId (extMk os s)) := by
  have hh := extMk_head (s := s) hl
  have hlen : (extMk (b :: os) s).length = 4 + 8 * (os.length + 1) + s.length := by
    simp only [extMk, List.length_append, encodeLE_length, flat8_length, List.length_cons]
  have hh' : extHead (extMk (b :: os) s) = 4 + 8 * (os.length + 1) := by
    rw [hh]; simp only [List.length_append, encodeLE_length, flat8_length, List.length_cons]
  have e : extMk (b :: os) s = encodeLE 4 (os.length + 1) ++ (encodeLE 8 b ++ (os.flatMap (encodeLE 8) ++ s)) := by
    simp [extMk, List.append_assoc]
  have e4 : (extMk (b :: os) s).drop 4 = encodeLE 8 b ++ (os.flatMap (encodeLE 8) ++ s) := by
    rw [e]; exact List.drop_left' (encodeLE_length _ _)
  have e12 : (extMk (b :: os) s).drop 12 = os.flatMap (encodeLE 8) ++ s := by
    rw [show 12 = 4 + 8 from rfl, ← List.drop_drop, e4]; exact List.drop_left' (encodeLE_length _ _)
  have d8 : decodeLE (((extMk (b :: os) s).drop 4).take 8) = b := by
    rw [e4, List.take_left' (encodeLE_length _ _), decodeLE_encodeLE]; omega
  have g : (b != allocMetaBlockId && b != extBlockId && decide (12 ≤ extHead (extMk (b :: os) s)) &&
      decide (extHead (extMk (b :: os) s) ≤ (extMk (b :: os) s).length) && decodeLE (((extMk (b :: os) s).drop 4).take 8) == b) = true := by
    rw [d8, hh', hlen]; simp [h1, h2]; omega
  simp only [extStep, hx, g, guard, ite_true, Res.bind_eq, Res.bind_ok, hb, beq_self_eq_true, extMk_count hl, e12]
  simp [extMk, List.append_assoc, pure]

theorem extStep_stream {m : Mem} {os : List Nat} {s : List UInt8} {fb fo b o n : Nat} {blk : Block}
    (hx : m extBlockId = some (extMk os s)) (hl : os.length < 4294967296)
    (hb : m b = some blk) (hn : o + n ≤ blk.length) :
    ∃ v s', v < 4294967296 ∧ extStep (.stream n) m [.ptr fb fo, .ptr b o] = .ok (.int IntTy.u32 v, m.upd extBlockId (extMk os s')) ∧ ∃ k, s' = s.drop k := by
  refine ⟨decodeLE (scriptTake s 4), s.drop 4, ?_, ?_, _, rfl⟩
  · have := decodeLE_lt' (scriptTake s 4); rwa [scriptTake_length] at this
  · have hrd : readBytes m b o n = .ok ((blk.drop o).take n) := by simp only [readBytes, hb]; rw [if_pos hn]
    simp only [extStep, hx, hrd, Res.bind_eq, Res.bind_ok, extMk_drop hl, extMk_take hl]; rfl

end GlTF.C
