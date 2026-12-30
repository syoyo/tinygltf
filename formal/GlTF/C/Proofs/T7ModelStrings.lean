import GlTF.C.Proofs.T7WriterKeys
import GlTF.C.Proofs.T7Strings

/-! String array members, including the temporary array's ownership. -/
namespace GlTF.C.Proofs.Convert.Record
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

def optString (s : Bytes) : Option Bytes := if s = [] then none else some s

theorem values_eq (vs : List Bytes) :
    StringArray.values (vs.map optString) = (vs.filter (· ≠ [])).map Value.string := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    unfold StringArray.values at *
    by_cases e : v = [] <;> simp [optString,e,ih] <;> simpa [optString] using ih

def ModelStrings (orig : Mem) (p : Val) (pe le : Expr) (vs : List Bytes) :=
  ∃ q, Load orig p pe q ∧ Load orig p le (.int IntTy.u32 vs.length) ∧
    vs.length < 4294967296 ∧
    ((vs = [] ∧ (q = .null ∨ ∃ a o, q = .ptr a o)) ∨
     (vs ≠ [] ∧ ∃ sb off blk, q = .ptr sb off ∧ sb < stackBlockBase ∧ orig sb = some blk ∧
       ∀ {n t}, Reads orig n → stackBlockBase ≤ t → ∀ i v, (vs.map optString)[i]? = some v → StringArray.Field n t blk (off+i*16) v))

theorem modelStringsStep {c : Ctx} {ko : Nat} {k : String} {fs : Fields} {pe le : Expr} {vs : List Bytes}
    (room : c.depth+1 < 65536) (ky : key c.orig ko k) (src : ModelStrings c.orig c.p pe le vs)
    (ne : str k ∉ names fs) (len : fs.length ≤ 16) :
    Step c (emitted fs) (.callS (some c.d) 323 [.var c.dst,keyE ko,pe,le])
      (emitted (add fs k (Write.oStrs vs))) := by
  apply basic ne len
  intro ref m l rd vars h size
  obtain ⟨q,ptr,count,small,rep⟩ := src
  have cap : c.depth < 65536 := by omega
  have ev : EvArgs Gen.prog ⟨l,m,false⟩ [.var c.dst,keyE ko,pe,le]
      [.ptr c.b 0,.ptr 4096 ko,q,.int IntTy.u32 vs.length] :=
    .cons (.var vars.dest) (.cons (.const _) (.cons (ptr (rd.trans h.reads) vars.input)
      (.cons (count (rd.trans h.reads) vars.input) .nil)))
  rcases rep with ⟨rfl,omitted⟩ | ⟨nz,sb,off,blk,rfl,low,hm,fields⟩
  · obtain ⟨_,out,ex,same⟩ := NumberKind.skip 319
      (lc := frameLocals [0,1,2,3] [.ptr c.b 0,.ptr 4096 ko,q,.int IntTy.u32 0])
      (p := q) (n := 0) h.stack cap rfl rfl (by
        rcases omitted with rfl | ⟨a,o,rfl⟩
        · exact .inl rfl
        · exact .inr ⟨a,o,rfl,rfl⟩)
    refine ⟨true,_,ExS.callS_dst (fn := ⟨[0,1,2,3],NumberKind.serializeBody 319⟩) ev rfl rfl ex,?_⟩
    rw [same]
    exact h
  let ws := vs.map optString
  have eq : ws.length = vs.length := List.length_map _
  rw [← eq] at ev small
  have nz' : ws.length ≠ 0 := by simpa [eq] using nz
  let t := stackSlot c.depth
  let mz := m.upd t zeroCell
  let lc := frameLocals [0,1,2,3] [.ptr c.b 0,.ptr 4096 ko,.ptr sb off,.int IntTy.u32 ws.length]
  let l4 := lc.upd 4 (.ptr t 0)
  obtain ⟨empty,bt,h'⟩ := h.allocate cap zeroCell
  have tc : Cell mz t := Slot h.stack cap (by simp [zeroCell])
  have push := h.stack.exec (p := Gen.prog) (lc := lc) (d := 4) (n := 24) cap (by decide)
  have test : EvE Gen.prog ⟨l4,mz,false⟩
      (.lor (.un .lnot IntTy.i32 (.var 2))
        (.bin .eq (some IntTy.u32) (.var 3) (.cast IntTy.u32 zero))) (boolVal false) := by
    have cmp := evalBin_eq_u32 ws.length 0 small (by decide)
    rw [decide_eq_false nz'] at cmp
    exact EvE.lor_false (evLnotPtr (EvE.var (v := .ptr sb off) rfl)) rfl
      (EvE.bin (EvE.var rfl) (EvE.cast (EvE.const _) rfl) cmp) rfl
  obtain ⟨mid,r,build,post⟩ := StringArray.call (lc := l4) (d := 5)
    (args := [.var 2,.var 3,.var 4]) (a := sb) (b := t) (blk := zeroCell)
    (fields (rd.trans h'.reads) tc.1) h'.stack room ((rd.trans h'.reads sb low (by simp [hm])).trans hm)
    (lowMeta low) (by have := tc.1; omega) small (by simp [← show t = stackSlot c.depth from rfl])
    (by simp [zeroCell]) (Nat.ne_of_lt tc.2.1) (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) .nil)))
  simp only [Write.oStrs,ite_eq_right nz,← values_eq]
  rcases post with ⟨rfl,ids,state⟩ | ⟨rfl,fail⟩
  · have keep : Preserved mz mid t t := fun x live xt _ xm =>
      state.frame x xt (fun hx => by unfold mz t at live; rw [(state.owned x hx).2] at live; contradiction) xm
    have old : (mz t).isSome := by simp [mz]
    have live : (mid t).isSome := by obtain ⟨_,hb,_⟩ := valAt_type state.val; simp [hb]
    have st := stack_after h'.stack live live old old (fun x high xt _ xm =>
      state.frame x xt (fun hx => Nat.not_lt.mpr high (state.owned _ hx).1) xm)
    obtain ⟨ok,out,take,done,_⟩ := h'.take (lc := l4.upd 5 (.int IntTy.i32 1)) (d := 5)
      (args := [.var 0,.var 1,.var 4]) tc bt empty (keyNow ky rd) (by omega) st keep
      ⟨state.val,state.owned⟩ (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) .nil)))
    exact ⟨ok,_,ExS.callS_dst (fn := ⟨[0,1,2,3],NumberKind.serializeBody 319⟩) ev rfl rfl
      (ExS.seq push (ExS.seq (ExS.ite (bc := false) test rfl ExS.skip)
      (ExS.seq build (ExS.seq (ExS.ite (bc := false) (vc := boolVal false)
        (EvE.un (EvE.var (v := .int IntTy.i32 1) rfl) rfl) rfl ExS.skip)
        (ExS.seq take (ExS.ret (EvE.var (by simp)))))))),
      Done.restore h.stack (Nat.le_succ _) h.live h.frame done⟩
  · have keep : Preserved mz mid t t := fun x _ xt _ xm => fail.2 x xt xm
    obtain ⟨_,tree⟩ := h'.tree
    have bad : Failed ref mid c.b c.b := ⟨(tree.keep tc.1 bt keep).dispose, fun x live xb _ xm =>
      (fail.2 x (fun e => by rw [e,empty] at live; contradiction) xm).trans (h'.frame x live xb xb xm)⟩
    exact ⟨false,_,ExS.callS_dst (fn := ⟨[0,1,2,3],NumberKind.serializeBody 319⟩) ev rfl rfl
      (ExS.seq push (ExS.seq (ExS.ite (bc := false) test rfl ExS.skip)
      (ExS.seq build (ExS.seq_ret (ExS.ite (bc := true) (vc := boolVal true)
        (EvE.un (EvE.var (v := .int IntTy.i32 0) rfl) rfl) rfl (ExS.ret (EvE.const _))))))),
      Done.restore (ok := false) h.stack (Nat.le_refl _) h.live h.frame bad⟩

end GlTF.C.Proofs.Convert.Record
