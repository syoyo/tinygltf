import GlTF.C.Proofs.T7Record

/-! Entry to tg3_write_to_memory (368). Output reset happens before
    argument validation. Neither the options nor the error stack need to
    be readable on this path. -/
namespace GlTF.C.Proofs.PublicWrite
open GlTF GlTF.C
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def Ptr (v : Val) := v = .null ∨ ∃ b o, v = .ptr b o

def Writable (m : Mem) (v : Val) :=
  v = .null ∨ ∃ b o blk, v = .ptr b o ∧ m b = some blk ∧ o + 8 ≤ blk.length

def clear (m : Mem) (p : Val) : Mem :=
  match p with
  | .ptr b o =>
    match m b with
    | some blk => m.upd b (blk.take o ++ encodeLE 8 0 ++ blk.drop (o+8))
    | none => m
  | _ => m

def stack (m : Mem) (depth : Nat) :=
  ((m.upd (stackSlot depth) (List.replicate 160 0)).upd
    (stackSlot (depth+1)) (List.replicate 24 0)).upd (stackSlot (depth+2)) (List.replicate 8 0)

def locals (l : Locals) (depth : Nat) :=
  ((l.upd 5 (.ptr (stackSlot depth) 0)).upd 6 (.ptr (stackSlot (depth+1)) 0)).upd 8
    (.ptr (stackSlot (depth+2)) 0)

def resetData := Stmt.ite (.var 2) (.store .ptr (.var 2) (.const .null)) .skip
def resetSize := Stmt.ite (.var 3) (.store (.int IntTy.u64) (.var 3)
  (.cast IntTy.u64 (.const (.int IntTy.i32 0)))) .skip
def missing (i : Nat) := Expr.un .lnot IntTy.i32 (.var i)
def invalid := Expr.lor (.lor (missing 0) (missing 2)) (missing 3)
def error := Stmt.ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 80))))
def check := Stmt.ite invalid error .skip

variable {m : Mem} {l : Locals} {p q model opt err : Val} {depth : Nat}

theorem survives {n : Mem} (h : Writable m p) (same : ∀ b, (m b).isSome → n b = m b) :
    Writable n p := by
  rcases h with rfl | ⟨b,o,blk,rfl,hm,len⟩
  · exact .inl rfl
  exact .inr ⟨b,o,blk,rfl,(same b (by simp [hm])).trans hm,len⟩

theorem afterClear (h : Writable m q) (p : Val) : Writable (clear m p) q := by
  rcases h with rfl | ⟨b,o,blk,rfl,hm,len⟩
  · exact .inl rfl
  cases p with
  | ptr a i =>
    by_cases eq : b = a
    · subst a
      refine .inr ⟨b,o,blk.take i ++ encodeLE 8 0 ++ blk.drop (i+8),rfl,by simp [clear,hm],?_⟩
      simp [encodeLE_length]; omega
    · refine .inr ⟨b,o,blk,rfl,?_,len⟩
      cases e : m a <;> simp [clear,e,hm,eq]
  | _ => exact .inr ⟨b,o,blk,rfl,hm,len⟩

theorem dataStep (hp : l 2 = some p) (h : Writable m p) :
    ExS Gen.prog ⟨l,m,false⟩ resetData .normal ⟨l,clear m p,false⟩ := by
  rcases h with rfl | ⟨b,o,blk,rfl,hm,len⟩
  · exact ExS.ite (bc := false) (.var hp) rfl ExS.skip
  exact ExS.ite (bc := true) (.var hp) rfl (ExS.store (.var hp) (.const _) rfl (by
    simp [store,writeBytes,clear,hm,ptrPack,encodeLE_length,len]))

theorem sizeStep (hp : l 3 = some p) (h : Writable m p) :
    ExS Gen.prog ⟨l,m,false⟩ resetSize .normal ⟨l,clear m p,false⟩ := by
  rcases h with rfl | ⟨b,o,blk,rfl,hm,len⟩
  · exact ExS.ite (bc := false) (.var hp) rfl ExS.skip
  exact ExS.ite (bc := true) (.var hp) rfl
    (ExS.store (.var hp) (.cast (.const _) (v := .int IntTy.u64 0) rfl) rfl (by
      simp [store,writeBytes,clear,hm,show IntTy.u64.bytes = 8 by rfl,encodeLE_length,len]))

theorem notPtr {i : Nat} (hp : l i = some p) (h : Ptr p) :
    EvE Gen.prog ⟨l,m,false⟩ (missing i) (boolVal (decide (p = .null))) := by
  rcases h with rfl | ⟨b,o,rfl⟩
  · exact evLnotNull (.var hp)
  · exact evLnotPtr (.var hp)

theorem either {a b : Expr} {x y : Bool} {s : State}
    (ha : EvE Gen.prog s a (boolVal x)) (hb : EvE Gen.prog s b (boolVal y)) :
    EvE Gen.prog s (.lor a b) (boolVal (x || y)) := by
  cases x with
  | true => exact EvE.lor_true ha rfl
  | false => exact EvE.lor_false ha rfl hb (truthy_boolVal _)

theorem ptrOf (h : Writable m p) : Ptr p := by
  rcases h with h | ⟨b,o,_,eq,_⟩
  · exact .inl h
  exact .inr ⟨b,o,eq⟩

theorem test (hm : l 0 = some model) (hp : l 2 = some p) (hq : l 3 = some q)
    (am : Ptr model) (ap : Ptr p) (aq : Ptr q) :
    EvE Gen.prog ⟨l,m,false⟩ invalid (boolVal (decide (model = .null ∨ p = .null ∨ q = .null))) := by
  simpa [invalid,Bool.or_assoc] using either (either (notPtr (m := m) hm am) (notPtr hp ap)) (notPtr hq aq)

def prepared (m : Mem) (depth : Nat) (p q : Val) := clear (clear (stack m depth) p) q

theorem enter {r : Outcome} {s : State} {rest : Stmt}
    (st : StackPrefix m depth) (room : depth+3 ≤ 65536)
    (hp : l 2 = some p) (hq : l 3 = some q) (ap : Writable m p) (aq : Writable m q)
    (next : ExS Gen.prog ⟨locals l depth,prepared m depth p q,false⟩ rest r s) :
    ExS Gen.prog ⟨l,m,false⟩
      (.seq (.ext (.stack 160) (some 5) []) (.seq (.ext (.stack 24) (some 6) [])
        (.seq (.ext (.stack 8) (some 8) []) (.seq resetData (.seq resetSize rest))))) r s := by
  have cap : depth < 65536 := by omega
  have cap1 : depth+1 < 65536 := by omega
  have cap2 : depth+2 < 65536 := by omega
  have keep (b : Nat) (live : (m b).isSome) : stack m depth b = m b := by
    have ne (i : Nat) (h : depth ≤ i) (lt : i < 65536) : b ≠ stackSlot i := by
      intro eq
      simp [eq,st.free i h lt] at live
    simp [stack,ne depth (by omega) cap,ne (depth+1) (by omega) cap1,ne (depth+2) (by omega) cap2]
  have s1 := st.push cap (List.replicate 160 0)
  have s2 := s1.push cap1 (List.replicate 24 0)
  exact ExS.seq (st.exec cap (by decide)) (ExS.seq (s1.exec cap1 (by decide))
    (ExS.seq (s2.exec cap2 (by decide)) (ExS.seq (dataStep (by simp [hp]) (survives ap keep))
      (ExS.seq (sizeStep (by simp [hq]) (afterClear (survives aq keep) p)) next))))

theorem invalid_args (opt err : Val) (st : StackPrefix m depth) (room : depth+3 ≤ 65536)
    (am : Ptr model) (ap : Writable m p) (aq : Writable m q)
    (bad : model = .null ∨ p = .null ∨ q = .null) :
    ∃ K, ∀ n, K ≤ n → callFunc Gen.prog n 368 [model,err,p,q,opt] m =
      .ok (some (.int IntTy.u32 80),prepared m depth p q) := by
  let l := frameLocals [0,1,2,3,4] [model,err,p,q,opt]
  have ev := test (m := prepared m depth p q) (l := locals l depth) rfl rfl rfl am (ptrOf ap) (ptrOf aq)
  rw [decide_eq_true bad] at ev
  have ex : ExS Gen.prog ⟨l,m,false⟩ Gen.tg3_write_to_memory.body (.ret (some (.int IntTy.u32 80)))
      ⟨locals l depth,prepared m depth p q,false⟩ :=
    enter st room rfl rfl ap aq (ExS.seq_ret (ExS.ite (bc := true) ev rfl
      (ExS.ret (.cast (.const _) rfl))))
  exact callFunc_of_ExS (fn := Gen.tg3_write_to_memory) rfl rfl ex

end GlTF.C.Proofs.PublicWrite
