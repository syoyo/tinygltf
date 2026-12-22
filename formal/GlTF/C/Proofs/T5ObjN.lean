/-
  T5: nodes.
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

theorem has_ev {j : Nat} {p k : Val} {key : Bytes} (S : w.St m A c) (hj : lc j = some p) (hp : w.JV p (some ov))
    (hk : w.Key k key) : EvE Gen.prog ⟨lc, m, false⟩ (.call 127 [.var j, .const k]) (boolVal (get? ov key).isSome) := by
  obtain ⟨r, h1, h2⟩ := object_get_in_ev (s := ⟨frameLocals [0, 1] [p, k], m, true⟩) (a := .var 0) (ke := .var 1)
    (EvE.var rfl) (EvE.var rfl) (hp.at S) (hk.at S) hk.ne hk.len
  refine EvE.call (fn := Gen.tg3__json_has) (EvArgs.cons (EvE.var hj) (EvArgs.cons (EvE.const _) EvArgs.nil)) rfl rfl
    (ExS.ret (EvE.cond (bc := (get? ov key).isSome) h1 ?_ ?_))
  · have h2 : OptValIn w.J m r (get? ov key) := h2
    cases hg : get? ov key with
    | none => rw [hg] at h2; rw [show r = .null from h2]; rfl
    | some v => rw [hg] at h2; obtain ⟨b, o, _, rfl, _⟩ := h2; rfl
  · cases (get? ov key).isSome <;> exact EvE.const _

def nodeF (q qo : Nat) : List Fd := [I q qo 16 (-1), I q qo 20 (-1), I q qo 24 (-1), I q qo 28 (-1), I q qo 32 (-1),
  Sz q qo 0, Az q qo 40, Az q qo 56, Az q qo 288]

theorem init_node : w.InitOk 152 376 nodeF := by
  refine InitOk.of (fn := Gen.tg3__init_node) rfl rfl fun {m A c q qo lc} S O h0 => ?_
  refine Goal.zero [I q qo 16 0, I q qo 20 0, I q qo 24 0, I q qo 28 0, I q qo 32 0, Sz q qo 0, Az q qo 40, Az q qo 56,
    Az q qo 288] S O h0 (by omega) (by zero_fds) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r h0 rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r h0 rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r h0 rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r h0 rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r h0 rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.setF64 F64.one r h0 rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.setF64 F64.one r h0 rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.setF64 F64.one r h0 rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.setF64 F64.one r h0 rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.setF64 F64.one r h0 rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.setF64 F64.one r h0 rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.setF64 F64.one r h0 rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.last ?_
  refine Goal.setF64 F64.one r h0 rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  exact Goal.skip ⟨Or.inl rfl, _, _, r.weak (by unfold nodeF; fds_sub) id⟩

def NodeC (q qo : Nat) (x : Node) (m : Mem) : Prop :=
  I32 q (qo + 16) x.camera m ∧ I32 q (qo + 20) x.skin m ∧ I32 q (qo + 24) x.mesh m ∧ I32 q (qo + 28) x.light m ∧
    I32 q (qo + 32) x.emitter m ∧ ArrC 4 I32 q (qo + 40) x.lods m ∧ ArrC 4 I32 q (qo + 56) x.children m

theorem node_ok (hopt : w.Opts) : w.ObjOk Gen.fid_tg3__parse_node 376 NodeC FromJson.node := by
  intro m A c q qo lc args op ov S O hv ha
  refine Goal.call (fn := Gen.tg3__parse_node) ha rfl rfl ?_
  have a : w.Args (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) 1 2 op ov q qo := ⟨rfl, rfl, rfl, hv⟩
  show Wp _ (frameLocals [0, 1, 2] _) m _
  refine Goal.init (j := 2) init_node S O rfl fun m A c r => ?_
  norm_run r
  refine Goal.string false "name" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x0 r => ?_
  norm_run r
  refine Goal.int false "camera" (-1) r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x1 r => ?_
  norm_run r
  refine Goal.int false "skin" (-1) r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x2 r => ?_
  norm_run r
  refine Goal.int false "mesh" (-1) r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x3 r => ?_
  norm_run r
  refine Goal.ints false "children" r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x4 r => ?_
  norm_run r
  refine Goal.part (β := Unit) r (fun lc => w.Args lc 1 2 op ov q qo)
    (fun x => [I q qo 16 x1, I q qo 20 x2, I q qo 24 x3, ⟨56, 12, ArrC 4 I32 q (qo + 56) x4⟩, Az q qo 40, I q qo 28 (-1), I q qo 32 (-1), Az q qo 288])
    (fun x => (((FromJson.string ov "name" = some x0 ∧ FromJson.int ov "camera" (-1) = some x1) ∧ FromJson.int ov "skin" (-1) = some x2) ∧
      FromJson.int ov "mesh" (-1) = some x3) ∧ FromJson.ints ov "children" = some x4)
    (Goal.ite (has_ev (key := str "matrix") r.T.st a.ho hv (by key_lit r.T.st)) (truthy_boolVal _) (fun _ => ?_) fun _ =>
      Goal.partEnd () r a (by fds_sub) fun h => by simp [h]) fun lc m A c _ a r => ?_
  norm_run r
  · refine Goal.fixedU (n := 16) "matrix" r a (by key_lit r.T.st) rfl (by omega) (by omega) fun m A c r => ?_
    norm_run r
    refine Goal.last ?_
    refine Goal.setI32 1 r a.hp rfl (by omega) (EvE.const _) fun m A c r => ?_
    norm_run r
    exact Goal.partEnd () r a (by fds_sub) fun h => by simp [h]
  refine Goal.part (β := Unit) r (fun lc => w.Args lc 1 2 op ov q qo)
    (fun x => [I q qo 16 x1, I q qo 20 x2, I q qo 24 x3, ⟨56, 12, ArrC 4 I32 q (qo + 56) x4⟩, Az q qo 40, I q qo 28 (-1), I q qo 32 (-1), Az q qo 288])
    (fun x => (((FromJson.string ov "name" = some x0 ∧ FromJson.int ov "camera" (-1) = some x1) ∧ FromJson.int ov "skin" (-1) = some x2) ∧
      FromJson.int ov "mesh" (-1) = some x3) ∧ FromJson.ints ov "children" = some x4)
    (Goal.ite (has_ev (key := str "translation") r.T.st a.ho hv (by key_lit r.T.st)) (truthy_boolVal _) (fun _ => Goal.last ?_) fun _ =>
      Goal.partEnd () r a (by fds_sub) fun h => h) fun lc m A c _ a r => ?_
  norm_run r
  · refine Goal.fixedU (n := 3) "translation" r a (by key_lit r.T.st) rfl (by omega) (by omega) fun m A c r => ?_
    norm_run r
    exact Goal.partEnd () r a (by fds_sub) fun h => h
  refine Goal.part (β := Unit) r (fun lc => w.Args lc 1 2 op ov q qo)
    (fun x => [I q qo 16 x1, I q qo 20 x2, I q qo 24 x3, ⟨56, 12, ArrC 4 I32 q (qo + 56) x4⟩, Az q qo 40, I q qo 28 (-1), I q qo 32 (-1), Az q qo 288])
    (fun x => (((FromJson.string ov "name" = some x0 ∧ FromJson.int ov "camera" (-1) = some x1) ∧ FromJson.int ov "skin" (-1) = some x2) ∧
      FromJson.int ov "mesh" (-1) = some x3) ∧ FromJson.ints ov "children" = some x4)
    (Goal.ite (has_ev (key := str "rotation") r.T.st a.ho hv (by key_lit r.T.st)) (truthy_boolVal _) (fun _ => Goal.last ?_) fun _ =>
      Goal.partEnd () r a (by fds_sub) fun h => h) fun lc m A c _ a r => ?_
  norm_run r
  · refine Goal.fixedU (n := 4) "rotation" r a (by key_lit r.T.st) rfl (by omega) (by omega) fun m A c r => ?_
    norm_run r
    exact Goal.partEnd () r a (by fds_sub) fun h => h
  refine Goal.part (β := Unit) r (fun lc => w.Args lc 1 2 op ov q qo)
    (fun x => [I q qo 16 x1, I q qo 20 x2, I q qo 24 x3, ⟨56, 12, ArrC 4 I32 q (qo + 56) x4⟩, Az q qo 40, I q qo 28 (-1), I q qo 32 (-1), Az q qo 288])
    (fun x => (((FromJson.string ov "name" = some x0 ∧ FromJson.int ov "camera" (-1) = some x1) ∧ FromJson.int ov "skin" (-1) = some x2) ∧
      FromJson.int ov "mesh" (-1) = some x3) ∧ FromJson.ints ov "children" = some x4)
    (Goal.ite (has_ev (key := str "scale") r.T.st a.ho hv (by key_lit r.T.st)) (truthy_boolVal _) (fun _ => Goal.last ?_) fun _ =>
      Goal.partEnd () r a (by fds_sub) fun h => h) fun lc m A c _ a r => ?_
  norm_run r
  · refine Goal.fixedU (n := 3) "scale" r a (by key_lit r.T.st) rfl (by omega) (by omega) fun m A c r => ?_
    norm_run r
    exact Goal.partEnd () r a (by fds_sub) fun h => h
  refine Goal.doubles "weights" r a (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x5 r => ?_
  norm_run r
  refine Goal.get' "extensions" r.T.st a.ho hv ?_ fun p hp => ?_
  · key_lit r.T.st
  refine Goal.part (β := Int32 × Int32 × List Int32) r (fun lc => w.Args lc 1 2 op ov q qo)
    (fun x => [I q qo 16 x1, I q qo 20 x2, I q qo 24 x3, ⟨56, 12, ArrC 4 I32 q (qo + 56) x4⟩, I q qo 28 x.1, I q qo 32 x.2.1, ⟨40, 12, ArrC 4 I32 q (qo + 40) x.2.2⟩])
    (fun x => (((((FromJson.string ov "name" = some x0 ∧ FromJson.int ov "camera" (-1) = some x1) ∧ FromJson.int ov "skin" (-1) = some x2) ∧
      FromJson.int ov "mesh" (-1) = some x3) ∧ FromJson.ints ov "children" = some x4) ∧ FromJson.doubles ov "weights" = some x5) ∧
      ifObj (ext? ov "KHR_lights_punctual") (-1) (fun e => FromJson.int e "light" (-1)) = some x.1 ∧
      ifObj (ext? ov "KHR_audio") (-1) (fun e => FromJson.int e "emitter" (-1)) = some x.2.1 ∧ FromJson.lods ov = some x.2.2) ?_
    fun lc m A c x a r => ?_
  norm_run r
  · refine Goal.isObj r.T.st rfl hp (fun e he hp => ?_) fun he => ?_
    · refine Goal.oget "KHR_lights_punctual" r.T.st (jo := 3) (by simp [Locals.upd]) hp ?_ fun p1 hp1 => ?_
      · key_lit r.T.st
      refine Goal.oget "KHR_audio" r.T.st (jo := 3) (by simp [Locals.upd]) hp ?_ fun p2 hp2 => ?_
      · key_lit r.T.st
      refine Goal.oget "MSFT_lod" r.T.st (jo := 3) (by simp [Locals.upd]) hp ?_ fun p3 hp3 => ?_
      · key_lit r.T.st
      have ha : w.Args _ 1 2 op ov q qo := (by args_ok : w.Args ((((lc.upd 3 p).upd 4 p1).upd 5 p2).upd 6 p3) 1 2 op ov q qo)
      generalize hl : ((((lc.upd 3 p).upd 4 p1).upd 5 p2).upd 6 p3) = l at ha ⊢
      have l4 : l 4 = some p1 := by rw [← hl]; rfl
      have l5 : l 5 = some p2 := by rw [← hl]; rfl
      have l6 : l 6 = some p3 := by rw [← hl]; rfl
      refine Goal.part (β := Int32) r (· = l)
        (fun x => [I q qo 16 x1, I q qo 20 x2, I q qo 24 x3, ⟨56, 12, ArrC 4 I32 q (qo + 56) x4⟩, I q qo 28 x, I q qo 32 (-1), Az q qo 40])
        (fun x => (((((FromJson.string ov "name" = some x0 ∧ FromJson.int ov "camera" (-1) = some x1) ∧ FromJson.int ov "skin" (-1) = some x2) ∧
          FromJson.int ov "mesh" (-1) = some x3) ∧ FromJson.ints ov "children" = some x4) ∧ FromJson.doubles ov "weights" = some x5) ∧
          ifObj (ext? ov "KHR_lights_punctual") (-1) (fun e => FromJson.int e "light" (-1)) = some x) ?_
        fun lc m A c x6 hlc r => ?_
      norm_run r
      · refine Goal.isObj r.T.st l4 hp1 (fun t ht hp1 => ?_) fun ht => ?_
        · refine Goal.last ?_
          refine Goal.int false "light" (-1) r (Base.at3 ha.base l4 hp1) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
            fun m A c y r => ?_
          norm_run r
          exact Goal.partEnd y r rfl (by fds_sub) fun h => ⟨h.1, by simp [ext?, ifObj, he, ht, h.2]⟩
        · exact Goal.partEnd (-1) r rfl (by fds_sub) fun h => ⟨h, by simp [ext?, ifObj, he, ht]⟩
      subst hlc
      refine Goal.part (β := Int32) r (· = lc)
        (fun x => [I q qo 16 x1, I q qo 20 x2, I q qo 24 x3, ⟨56, 12, ArrC 4 I32 q (qo + 56) x4⟩, I q qo 28 x6, I q qo 32 x, Az q qo 40])
        (fun x => ((((((FromJson.string ov "name" = some x0 ∧ FromJson.int ov "camera" (-1) = some x1) ∧ FromJson.int ov "skin" (-1) = some x2) ∧
          FromJson.int ov "mesh" (-1) = some x3) ∧ FromJson.ints ov "children" = some x4) ∧ FromJson.doubles ov "weights" = some x5) ∧
          ifObj (ext? ov "KHR_lights_punctual") (-1) (fun e => FromJson.int e "light" (-1)) = some x6) ∧
          ifObj (ext? ov "KHR_audio") (-1) (fun e => FromJson.int e "emitter" (-1)) = some x) ?_
        fun lc' m A c x7 hlc r => ?_
      norm_run r
      · refine Goal.isObj r.T.st l5 hp2 (fun t ht hp2 => ?_) fun ht => ?_
        · refine Goal.last ?_
          refine Goal.int false "emitter" (-1) r (Base.at3 ha.base l5 hp2) (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
            fun m A c y r => ?_
          norm_run r
          exact Goal.partEnd y r rfl (by fds_sub) fun h => ⟨h.1, by simp [ext?, ifObj, he, ht, h.2]⟩
        · exact Goal.partEnd (-1) r rfl (by fds_sub) fun h => ⟨h, by simp [ext?, ifObj, he, ht]⟩
      subst hlc
      refine Goal.isObj r.T.st l6 hp3 (fun t ht hp3 => ?_) fun ht => ?_
      · refine Goal.last ?_
        refine Goal.ints false "ids" r (Base.at3 ha.base l6 hp3) (by key_lit r.T.st) rfl rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
          fun m A c y r => ?_
        norm_run r
        exact Goal.partEnd (x6, x7, y) r ha (by fds_sub) fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, by simp [FromJson.lods, ext?, ifObj, he, ht, h.2]⟩
      · have r := r.arrZ (sz := 4) (C := I32) (d := 40) (by fd_mem)
        exact Goal.partEnd (x6, x7, []) r ha (by fds_sub) fun h => ⟨h.1.1, h.1.2, h.2, by simp [FromJson.lods, ext?, ifObj, he, ht]⟩
    · have r := r.arrZ (sz := 4) (C := I32) (d := 40) (by fd_mem)
      exact Goal.partEnd (-1, -1, []) r (by args_ok) (by fds_sub) fun h => ⟨h, by simp [ext?, ifObj, he], by simp [ext?, ifObj, he], by simp [FromJson.lods, ext?, ifObj, he]⟩
  refine Goal.extras hopt r a rfl (by omega) fun m A c r => ?_
  norm_run r
  refine r.done ⟨x1, x2, x3, x.1, x.2.1, x.2.2, x4⟩ (fun m h => ?_) fun _ h => ?_
  · exact ⟨h (I q qo 16 x1) (by fd_mem), h (I q qo 20 x2) (by fd_mem), h (I q qo 24 x3) (by fd_mem), h (I q qo 28 x.1) (by fd_mem), h (I q qo 32 x.2.1) (by fd_mem), h ⟨40, 12, ArrC 4 I32 q (qo + 40) x.2.2⟩ (by fd_mem), h ⟨56, 12, ArrC 4 I32 q (qo + 56) x4⟩ (by fd_mem)⟩
  · simp [FromJson.node, h]

end World
end GlTF.C.Proofs
