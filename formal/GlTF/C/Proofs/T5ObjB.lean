/-
  T5: accessors.
-/
import GlTF.C.Proofs.T5ObjS
import GlTF.C.Proofs.T5AccType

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

def AccessorC (q qo : Nat) (x : Accessor) (m : Mem) : Prop :=
  I32 q (qo + 16) x.bufferView m ∧ U64 q (qo + 24) x.byteOffset m ∧ I32 q (qo + 32) x.normalized m ∧
    I32 q (qo + 36) x.componentType m ∧ U64 q (qo + 40) x.count m ∧ I32 q (qo + 48) x.type m ∧
    ArrC 8 D64 q (qo + 56) x.minValues m ∧ ArrC 8 D64 q (qo + 72) x.maxValues m ∧ SparseC q (qo + 88) x.sparse m

theorem accessor_ok (hopt : w.Opts) : w.ObjOk Gen.fid_tg3__parse_accessor 416 AccessorC FromJson.accessor := by
  intro m A c q qo lc args op ov S O hv ha
  refine Goal.call (fn := Gen.tg3__parse_accessor) ha rfl rfl ?_
  have a : w.Args (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) 1 2 op ov q qo := ⟨rfl, rfl, rfl, hv⟩
  show Wp _ (frameLocals [0, 1, 2] _) m _
  refine Goal.zero [Sz q qo 0, I q qo 16 0, U q qo 24 0, I q qo 32 0, I q qo 36 0, U q qo 40 0, I q qo 48 0, Az q qo 56, Az q qo 72] S O a.hp (by omega)
    (by zero_fds) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r a.hp rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r a.hp rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r a.hp rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.string false "name" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x0 r => ?_
  norm_run r
  refine Goal.int false "bufferView" (-1) r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x1 r => ?_
  norm_run r
  refine Goal.uint64 false "byteOffset" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x2 r => ?_
  norm_run r
  refine Goal.bool "normalized" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x3 r => ?_
  norm_run r
  refine Goal.int true "componentType" (-1) r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x4 r => ?_
  norm_run r
  refine Goal.uint64 true "count" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x5 r => ?_
  norm_run r
  refine Goal.res (d := 48) (k := 4) r (by omega) (accessorType_ok r.T.st (r.out.sub (by omega) (by omega))
    (r.now (off := 48) (wd := 4) (by fd_mem)) hv (EvArgs.cons (EvE.var rfl) (EvArgs.cons (EvE.var rfl)
      (EvArgs.cons (r.out.offE (j := 2) rfl rfl (by omega)) EvArgs.nil)))) fun m A c x6 r => ?_
  norm_run r
  refine Goal.doubles "min" r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x7 r => ?_
  norm_run r
  refine Goal.doubles "max" r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x8 r => ?_
  norm_run r
  refine Goal.obj (sparse_ok hopt) r a rfl (by omega) fun m A c x9 r => ?_
  norm_run r
  refine Goal.extras hopt r a rfl (by omega) fun m A c r => ?_
  norm_run r
  refine r.done ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9⟩ (fun m h => ?_) fun _ h => ?_
  · exact ⟨h (I q qo 16 x1) (by fd_mem), h (U q qo 24 x2) (by fd_mem), h (I q qo 32 x3) (by fd_mem), h (I q qo 36 x4) (by fd_mem), h (U q qo 40 x5) (by fd_mem), h (I q qo 48 x6) (by fd_mem), h ⟨56, 12, ArrC 8 D64 q (qo + 56) x7⟩ (by fd_mem), h ⟨72, 12, ArrC 8 D64 q (qo + 72) x8⟩ (by fd_mem), h ⟨88, 256, SparseC q (qo + 88) x9⟩ (by fd_mem)⟩
  · obtain ⟨⟨⟨⟨h, h6⟩, h7⟩, h8⟩, h9⟩ := h
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h6
    simp [FromJson.accessor, h, hs, h7, h8, h9]

end World
end GlTF.C.Proofs
