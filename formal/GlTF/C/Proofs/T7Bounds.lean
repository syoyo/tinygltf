import GlTF.C.Proofs.T7WriterKeys
import GlTF.C.Proofs.T7Numbers

/-! Numeric array members, including the temporary array's ownership. -/
namespace GlTF.C.Proofs.Convert.Record
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

def Numeric {α : Type} (kind : NumberKind) (f : α → Value) (orig : Mem) (p : Val) (pe le : Expr) (vs : List α) :=
  ∃ q, Load orig p pe q ∧ Load orig p le (.int IntTy.u32 vs.length) ∧
    vs.length < 4294967296 ∧
    ((vs = [] ∧ (q = .null ∨ ∃ a o, q = .ptr a o)) ∨
     (vs ≠ [] ∧ ∃ sb off blk, q = .ptr sb off ∧ sb < stackBlockBase ∧ orig sb = some blk ∧
       ∀ i v, (vs.map f)[i]? = some v → kind.Field blk off i v))

theorem numericStep {α : Type} (kind : NumberKind) (f : α → Value) {c : Ctx} {ko : Nat} {k : String} {fs : Fields} {pe le : Expr} {vs : List α}
    (room : c.depth+1 < 65536) (ky : key c.orig ko k) (src : Numeric kind f c.orig c.p pe le vs)
    (ne : str k ∉ names fs) (len : fs.length ≤ 16) :
    Step c (emitted fs) (.callS (some c.d) kind.serializeId [.var c.dst,keyE ko,pe,le])
      (emitted (add fs k (Write.oList f vs))) := by
  apply basic ne len
  intro ref m l rd vars h size
  obtain ⟨q,ptr,count,small,rep⟩ := src
  have cap : c.depth < 65536 := by omega
  have ev : EvArgs Gen.prog ⟨l,m,false⟩ [.var c.dst,keyE ko,pe,le]
      [.ptr c.b 0,.ptr 4096 ko,q,.int IntTy.u32 vs.length] :=
    .cons (.var vars.dest) (.cons (.const _) (.cons (ptr (rd.trans h.reads) vars.input)
      (.cons (count (rd.trans h.reads) vars.input) .nil)))
  rcases rep with ⟨rfl,omitted⟩ | ⟨nz,sb,off,blk,rfl,low,hm,fields⟩
  · obtain ⟨_,out,ex,same⟩ := NumberKind.skip kind.arrayId
      (lc := frameLocals [0,1,2,3] [.ptr c.b 0,.ptr 4096 ko,q,.int IntTy.u32 0])
      (p := q) (n := 0) h.stack cap rfl rfl (by
        rcases omitted with rfl | ⟨a,o,rfl⟩
        · exact .inl rfl
        · exact .inr ⟨a,o,rfl,rfl⟩)
    refine ⟨true,_,ExS.callS_dst (fn := ⟨[0,1,2,3],NumberKind.serializeBody kind.arrayId⟩) ev (NumberKind.serialize_translated kind) rfl ex,?_⟩
    rw [same]
    exact h
  let ws := vs.map f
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
  obtain ⟨mid,r,build,post⟩ := NumberKind.call kind (lc := l4) (d := 5)
    (args := [.var 2,.var 3,.var 4]) (sb := sb) (b := t) (o := 0) (blk := zeroCell)
    fields h'.stack room ((rd.trans h'.reads sb low (by simp [hm])).trans hm)
    (lowMeta low) (by have := tc.1; omega) small (by simp [← show t = stackSlot c.depth from rfl])
    (by simp [zeroCell]) (Nat.ne_of_lt tc.2.1) (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) .nil)))
  simp only [Write.oList,ite_eq_right nz]
  rcases post with ⟨rfl,ids,state⟩ | ⟨rfl,fail⟩
  · have keep : Preserved mz mid t t := fun x live xt _ xm =>
      state.frame x xt (fun hx => by unfold mz t at live; rw [(state.owned x hx).2] at live; contradiction) xm
    have st := state.stack h'.stack (by change (mz t).isSome; simp [mz])
    obtain ⟨ok,out,take,done,_⟩ := h'.take (lc := l4.upd 5 (.int IntTy.i32 1)) (d := 5)
      (args := [.var 0,.var 1,.var 4]) tc bt empty (keyNow ky rd) (by omega) st keep
      ⟨state.val,state.owned⟩ (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) .nil)))
    exact ⟨ok,_,ExS.callS_dst (fn := ⟨[0,1,2,3],NumberKind.serializeBody kind.arrayId⟩) ev (NumberKind.serialize_translated kind) rfl
      (ExS.seq push (ExS.seq (ExS.ite (bc := false) test rfl ExS.skip)
      (ExS.seq build (ExS.seq (ExS.ite (bc := false) (vc := boolVal false)
        (EvE.un (EvE.var (v := .int IntTy.i32 1) rfl) rfl) rfl ExS.skip)
        (ExS.seq take (ExS.ret (EvE.var (by simp)))))))),
      Done.restore h.stack (Nat.le_succ _) h.live h.frame done⟩
  · have keep : Preserved mz mid t t := fun x _ xt _ xm => fail.2 x xt xm
    obtain ⟨_,tree⟩ := h'.tree
    have bad : Failed ref mid c.b c.b := ⟨(tree.keep tc.1 bt keep).dispose, fun x live xb _ xm =>
      (fail.2 x (fun e => by rw [e,empty] at live; contradiction) xm).trans (h'.frame x live xb xb xm)⟩
    exact ⟨false,_,ExS.callS_dst (fn := ⟨[0,1,2,3],NumberKind.serializeBody kind.arrayId⟩) ev (NumberKind.serialize_translated kind) rfl
      (ExS.seq push (ExS.seq (ExS.ite (bc := false) test rfl ExS.skip)
      (ExS.seq build (ExS.seq_ret (ExS.ite (bc := true) (vc := boolVal true)
        (EvE.un (EvE.var (v := .int IntTy.i32 0) rfl) rfl) rfl (ExS.ret (EvE.const _))))))),
      Done.restore (ok := false) h.stack (Nat.le_refl _) h.live h.frame bad⟩

def Doubles (orig : Mem) (p : Val) (pe le : Expr) (vs : List F64) := Numeric .real Write.num orig p pe le vs

theorem numbersStep {c : Ctx} {ko : Nat} {k : String} {fs : Fields} {pe le : Expr} {vs : List F64}
    (room : c.depth+1 < 65536) (ky : key c.orig ko k) (src : Doubles c.orig c.p pe le vs)
    (ne : str k ∉ names fs) (len : fs.length ≤ 16) :
    Step c (emitted fs) (.callS (some c.d) 320 [.var c.dst,keyE ko,pe,le])
      (emitted (add fs k (Write.oNums vs))) := by
  exact numericStep .real Write.num room ky src ne len

def Integers (orig : Mem) (p : Val) (pe le : Expr) (vs : List Int32) := Numeric .int Write.i32 orig p pe le vs

theorem intsStep {c : Ctx} {ko : Nat} {k : String} {fs : Fields} {pe le : Expr} {vs : List Int32}
    (room : c.depth+1 < 65536) (ky : key c.orig ko k) (src : Integers c.orig c.p pe le vs)
    (ne : str k ∉ names fs) (len : fs.length ≤ 16) :
    Step c (emitted fs) (.callS (some c.d) 321 [.var c.dst,keyE ko,pe,le])
      (emitted (add fs k (Write.oInts vs))) := by
  exact numericStep .int Write.i32 room ky src ne len

end GlTF.C.Proofs.Convert.Record
