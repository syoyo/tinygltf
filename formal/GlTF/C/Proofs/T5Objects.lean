/-
  T5: the object parsers.
-/
import GlTF.C.Proofs.T5Obj

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace World
variable {w : World} {m : Mem} {A : Arena} {c : Block} {q qo : Nat} {lc : Locals} {args : List Expr}
  {op : Val} {ov : Value}

/-- A parser `f` of an `N`-byte struct from one JSON object, as a statement. -/
def ObjOk (w : World) {α : Type} (f N : Nat) (C : Nat → Nat → α → Mem → Prop) (spec : Value → Option α) : Prop :=
  ∀ {m : Mem} {A : Arena} {c : Block} {q qo : Nat} {lc : Locals} {args : List Expr} {op : Val} {ov : Value},
    w.St m A c → w.Out m A q qo N → w.JV op (some ov) →
    EvArgs Gen.prog ⟨lc, m, false⟩ args [.ptr w.cb 0, op, .ptr q qo] →
    ∃ m', ExS Gen.prog ⟨lc, m, false⟩ (.call none f args) .normal ⟨lc, m', false⟩ ∧
      w.Res m A c m' q qo N C (spec ov)

def SamplerC (q qo : Nat) (x : Sampler) (m : Mem) : Prop :=
  I32 q (qo + 16) x.minFilter m ∧ I32 q (qo + 20) x.magFilter m ∧ I32 q (qo + 24) x.wrapS m ∧
    I32 q (qo + 28) x.wrapT m

theorem sampler_ok (hopt : w.Opts) : w.ObjOk Gen.fid_tg3__parse_sampler 104 SamplerC FromJson.sampler := by
  intro m A c q qo lc args op ov S O hv ha
  refine Goal.call (fn := Gen.tg3__parse_sampler) ha rfl rfl ?_
  have a : w.Args (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) 1 2 op ov q qo := ⟨rfl, rfl, rfl, hv⟩
  show w.Goal m A c q qo 104 _ _ (frameLocals [0, 1, 2] _) m _
  refine Goal.zero [Sz q qo 0, I q qo 16 0, I q qo 20 0, I q qo 24 0, I q qo 28 0] S O a.hp (by omega)
    (by zero_fds) fun m A c r => ?_
  refine Goal.setI32 (-1) r a.hp rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  refine Goal.setI32 (-1) r a.hp rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  refine Goal.setI32 10497 r a.hp rfl (by omega) (EvE.const _) fun m A c r => ?_
  refine Goal.setI32 10497 r a.hp rfl (by omega) (EvE.const _) fun m A c r => ?_
  refine Goal.string false "name" r a (by key_lit S) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x0 r => ?_
  refine Goal.int false "minFilter" (-1) r a (by key_lit S) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x1 r => ?_
  refine Goal.int false "magFilter" (-1) r a (by key_lit S) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x2 r => ?_
  refine Goal.int false "wrapS" 10497 r a (by key_lit S) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x3 r => ?_
  refine Goal.int false "wrapT" 10497 r a (by key_lit S) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x4 r => ?_
  refine Goal.extras hopt r a rfl (by omega) fun m A c r => ?_
  refine r.done ⟨x1, x2, x3, x4⟩ (ExS.ret (EvE.const _)) (Or.inr ⟨_, rfl⟩) (fun m h => ?_) fun h => ?_
  · exact ⟨h (I q qo 16 x1) (by fd_mem), h (I q qo 20 x2) (by fd_mem), h (I q qo 24 x3) (by fd_mem),
      h (I q qo 28 x4) (by fd_mem)⟩
  · simp [FromJson.sampler, h]

end World
end GlTF.C.Proofs
