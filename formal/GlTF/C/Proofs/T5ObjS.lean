/-
  T5: sparse accessors.
-/
import GlTF.C.Proofs.T5Objects
import GlTF.C.Proofs.T5Fixed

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

def SparseC (q qo : Nat) (x : Sparse) (m : Mem) : Prop :=
  I32 q (qo + 0) x.count m ∧ I32 q (qo + 4) x.isSparse m ∧ U64 q (qo + 8) x.indices.byteOffset m ∧
    I32 q (qo + 16) x.indices.bufferView m ∧ I32 q (qo + 20) x.indices.componentType m ∧
    I32 q (qo + 96) x.values.bufferView m ∧ U64 q (qo + 104) x.values.byteOffset m

theorem sparse_ok (hopt : w.Opts) : w.ObjOk Gen.fid_tg3__parse_accessor_sparse 256 SparseC FromJson.sparse := by
  intro m A c q qo lc args op ov S O hv ha
  refine Goal.call (fn := Gen.tg3__parse_accessor_sparse) ha rfl rfl ?_
  have a : w.Args (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) 1 2 op ov q qo := ⟨rfl, rfl, rfl, hv⟩
  show Wp _ (frameLocals [0, 1, 2] _) m _
  refine Goal.get "sparse" S a.ho hv ?_ fun p hp => ?_
  · key_lit S
  replace a := a.keep (v := p) (j := 3) (by decide) (by decide) (by decide)
  refine Goal.zero [I q qo 0 0, I q qo 4 0, U q qo 8 0, I q qo 16 0, I q qo 20 0, I q qo 96 0, U q qo 104 0] S O a.hp (by omega)
    (by zero_fds) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r a.hp rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r a.hp rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.needObj r.T.st rfl hp (fun h v => ?_) fun t ht hp => ?_
  · refine r.fin {} (Or.inr ⟨_, rfl⟩) (fun m h => ?_) fun _ _ => by simp [FromJson.sparse, ifObj, h]
    exact ⟨h (I q qo 0 0) (by fd_mem), h (I q qo 4 0) (by fd_mem), h (U q qo 8 0) (by fd_mem), h (I q qo 16 (-1)) (by fd_mem), h (I q qo 20 0) (by fd_mem), h (I q qo 96 (-1)) (by fd_mem), h (U q qo 104 0) (by fd_mem)⟩
  refine Goal.setI32 (1) r a.hp rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.int true "count" (0) r (Base.at3 a.base rfl hp) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x1 r => ?_
  norm_run r
  refine Goal.part (β := SparseIndices) r (fun lc => w.Args lc 1 2 op ov q qo ∧ lc 3 = some p)
    (fun x => [I q qo 0 x1, I q qo 4 1, U q qo 8 x.byteOffset, I q qo 16 x.bufferView, I q qo 20 x.componentType, I q qo 96 (-1), U q qo 104 0])
    (fun x => (True ∧ FromJson.int t "count" 0 true = some x1) ∧
      ifObj (obj? t "indices") {} (fun t => do
      return ({ bufferView := ← FromJson.int t "bufferView" (-1) true
                componentType := ← FromJson.int t "componentType" 0 true
                byteOffset := ← FromJson.uint64 t "byteOffset" } : SparseIndices)) = some x) ?_
    fun lc m A c x2 aa r => ?_
  norm_run r
  · refine Goal.get "indices" r.T.st (by rfl) hp ?_ fun p1 hp1 => ?_
    · key_lit r.T.st
    refine Goal.isObj r.T.st rfl hp1 (fun t1 ht1 hp1 => ?_) fun ht1 => ?_
    · refine Goal.int true "bufferView" (-1) r (by args_ok : w.Args _ 4 2 p1 t1 q qo) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
        fun m A c y0 r => ?_
      norm_run r
      refine Goal.int true "componentType" (0) r (by args_ok : w.Args _ 4 2 p1 t1 q qo) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
        fun m A c y1 r => ?_
      norm_run r
      refine Goal.uint64 false "byteOffset" r (by args_ok : w.Args _ 4 2 p1 t1 q qo) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
        fun m A c y2 r => ?_
      norm_run r
      refine Goal.last ?_
      refine Goal.extras hopt r (by args_ok : w.Args _ 4 2 p1 t1 q qo) rfl (by omega) fun m A c r => ?_
      norm_run r
      exact Goal.partEnd ⟨y2, y0, y1⟩ r ⟨by args_ok, rfl⟩ (by fds_sub) fun h => ⟨h.1.1.1, by simp [ht1, ifObj, h]⟩
    · exact Goal.partEnd {} r ⟨by args_ok, rfl⟩ (by fds_sub) fun h => ⟨h, by simp [ht1, ifObj]⟩
  obtain ⟨a, h3⟩ := aa
  have b := Base.at3 a.base h3 hp
  refine Goal.part (β := SparseValues) r (fun lc => w.Args lc 1 2 op ov q qo ∧ lc 3 = some p)
    (fun x => [I q qo 0 x1, I q qo 4 1, U q qo 8 x2.byteOffset, I q qo 16 x2.bufferView, I q qo 20 x2.componentType, I q qo 96 x.bufferView, U q qo 104 x.byteOffset])
    (fun x => ((True ∧ FromJson.int t "count" 0 true = some x1) ∧
      ifObj (obj? t "indices") {} (fun t => do
      return ({ bufferView := ← FromJson.int t "bufferView" (-1) true
                componentType := ← FromJson.int t "componentType" 0 true
                byteOffset := ← FromJson.uint64 t "byteOffset" } : SparseIndices)) = some x2) ∧
      ifObj (obj? t "values") {} (fun t => do
      return ({ bufferView := ← FromJson.int t "bufferView" (-1) true
                byteOffset := ← FromJson.uint64 t "byteOffset" } : SparseValues)) = some x) ?_
    fun lc m A c x3 aa r => ?_
  norm_run r
  · refine Goal.get "values" r.T.st h3 hp ?_ fun p1 hp1 => ?_
    · key_lit r.T.st
    refine Goal.isObj r.T.st rfl hp1 (fun t1 ht1 hp1 => ?_) fun ht1 => ?_
    · refine Goal.int true "bufferView" (-1) r (by args_ok : w.Args _ 5 2 p1 t1 q qo) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
        fun m A c y0 r => ?_
      norm_run r
      refine Goal.uint64 false "byteOffset" r (by args_ok : w.Args _ 5 2 p1 t1 q qo) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
        fun m A c y1 r => ?_
      norm_run r
      refine Goal.last ?_
      refine Goal.extras hopt r (by args_ok : w.Args _ 5 2 p1 t1 q qo) rfl (by omega) fun m A c r => ?_
      norm_run r
      exact Goal.partEnd ⟨y0, y1⟩ r ⟨by args_ok, by simp [Locals.upd, h3]⟩ (by fds_sub) fun h => ⟨h.1.1, by simp [ht1, ifObj, h]⟩
    · exact Goal.partEnd {} r ⟨by args_ok, by simp [Locals.upd, h3]⟩ (by fds_sub) fun h => ⟨h, by simp [ht1, ifObj]⟩
  obtain ⟨a, h3⟩ := aa
  have b := Base.at3 a.base h3 hp
  refine Goal.extras hopt r b rfl (by omega) fun m A c r => ?_
  norm_run r
  refine r.done ⟨x1, 1, x2, x3⟩ (fun m h => ?_) fun _ h => ?_
  · exact ⟨h (I q qo 0 x1) (by fd_mem), h (I q qo 4 1) (by fd_mem), h (U q qo 8 x2.byteOffset) (by fd_mem), h (I q qo 16 x2.bufferView) (by fd_mem), h (I q qo 20 x2.componentType) (by fd_mem), h (I q qo 96 x3.bufferView) (by fd_mem), h (U q qo 104 x3.byteOffset) (by fd_mem)⟩
  · obtain ⟨⟨⟨-, h1⟩, h2⟩, h3⟩ := h
    simp only [Option.bind_eq_bind, Option.pure_def] at h2 h3
    simp [FromJson.sparse, ht, ifObj, h1]
    simp only [ifObj] at h2 h3
    rw [h2]; simp only [Option.bind_some]; rw [h3]; rfl

end World
end GlTF.C.Proofs
