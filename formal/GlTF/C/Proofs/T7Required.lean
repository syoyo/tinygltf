import GlTF.C.Proofs.T7SerializeString
import GlTF.C.Proofs.T7TextureSpec

import GlTF.C.Proofs.T7Fields

/-! Required string fields, including null data with a stale length. -/
namespace GlTF.C.Proofs.Convert
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

variable {orig m n : Mem} {a o b depth fuel ko d i : Nat} {s : Bytes}
  {lc : Locals} {args : List Expr} {ok : Bool} {es xs : Entries} {name : String}

private def dataE : Expr := .load .ptr (.field (.var 2) 0)
private def lenE : Expr := .load (.int IntTy.u32) (.field (.var 2) 8)
private def zeroE : Expr := .cast IntTy.u32 (.const (.int IntTy.i32 0))
theorem Obj.requiredString (h : Obj orig m depth b es) (room : depth < 65536)
    (size : 24*(es.length+1) < 18446744073709551616)
    (key : Key orig 4096 ko (str name)) (src : StringField orig a o s)
    (ev : EvArgs Gen.prog ⟨lc,m,false⟩ args [.ptr b 0,.ptr 4096 ko,.ptr a o]) :
    ∃ ok out, ExS Gen.prog ⟨lc,m,false⟩ (.callS (some d) 311 args) .normal
      ⟨lc.upd d (status ok),out,false⟩ ∧ Done orig out depth b (Write.setKey (str name) (.string s) es) ok := by
  let l := frameLocals [0,1,2] [.ptr b 0,.ptr 4096 ko,.ptr a o]
  obtain ⟨cell,p,sb,so,buf,rep,low,sl,bytes⟩ := src
  have cur : ModelString m a o cell p sb so s.length buf :=
    {rep with
      block := (h.reads a low (by simp [rep.block])).trans rep.block
      source := {rep.source with
        block := (h.reads sb sl (by simp [rep.source.block])).trans rep.source.block}}
  have hp : l 2 = some (.ptr a o) := rfl
  obtain ⟨data,_,small⟩ := cur.read hp
  have choose : EvE Gen.prog ⟨l,m,false⟩
      (.cond dataE dataE (.const (.ptr 4096 5375))) (.ptr sb so) := by
    rcases cur.source.address with e | ⟨e,rfl,rfl,_⟩
    · subst p
      exact EvE.cond (bc := true) data rfl data
    · subst p
      exact EvE.cond (bc := false) data rfl (EvE.const _)
  let j := l.upd 3 (.ptr sb so)
  obtain ⟨data',readLen,_⟩ := cur.read (lc := j) (by simp [j,hp])
  have chooseLen : EvE Gen.prog ⟨j,m,false⟩ (.cond dataE lenE zeroE) (.int IntTy.u32 s.length) := by
    rcases cur.source.address with e | ⟨e,_,_,hl⟩
    · subst p
      exact EvE.cond (bc := true) data' rfl (readLen (by simp))
    · subst p
      rw [hl]
      exact EvE.cond (bc := false) data' rfl (EvE.cast (EvE.const _) rfl)
  have slice : Slice orig sb so s :=
    ⟨⟨buf,rep.source.block,rep.source.space,bytes⟩,sl,rep.source.size⟩
  let u := j.upd 4 (.int IntTy.u64 s.length)
  obtain ⟨ok,out,put,done⟩ := h.stringSet (lc := u) (d := 5)
    (args := [.var 0,.var 1,.var 3,.var 4]) room key size slice
    (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) .nil))))
  have run : ExS Gen.prog ⟨l,m,false⟩ Gen.tg3__serialize_req_str.body
      (.ret (some (status ok))) ⟨u.upd 5 (status ok),out,false⟩ :=
    ExS.seq (ExS.set choose) (ExS.seq (ExS.set (EvE.cast chooseLen (evalCast_u64_u32 _ small)))
      (ExS.seq put (ExS.ret (EvE.var (by simp)))))
  exact ⟨ok,_,ExS.callS_dst (fn := Gen.tg3__serialize_req_str) ev rfl rfl run,
    Done.restore h.stack (Nat.le_refl _) h.live h.frame done⟩

namespace Record
variable {c : Ctx} {fs : Fields} {k : String} {e : Expr}

theorem requiredStep {bs : Bytes} (room : c.depth < 65536)
    (key : Key c.orig 4096 ko (str k)) (src : StringAt c.orig c.p e bs)
    (ne : str k ∉ names fs) (len : fs.length ≤ 16) :
    Step c (emitted fs) (.callS (some c.d) 311 [.var c.dst,keyE ko,e]) (emitted (add fs k (some (.string bs)))) := by
  obtain ⟨a,o,addr,field⟩ := src
  apply basic ne len
  intro ref m l rd vars h size
  exact h.requiredString room (by omega) (keyNow key rd) (stringNow field rd)
    (EvArgs.cons (EvE.var vars.dest) (EvArgs.cons (EvE.const _)
      (EvArgs.cons (addr (rd.trans h.reads) vars.input) EvArgs.nil)))

end Record
end GlTF.C.Proofs.Convert
