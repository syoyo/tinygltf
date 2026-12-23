/-
  T5: the object parsers.
-/
import GlTF.C.Proofs.T5Tactic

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

def SamplerC (q qo : Nat) (x : Sampler) (m : Mem) : Prop :=
  I32 q (qo + 16) x.minFilter m ∧ I32 q (qo + 20) x.magFilter m ∧ I32 q (qo + 24) x.wrapS m ∧
    I32 q (qo + 28) x.wrapT m

theorem sampler_ok (hopt : w.Opts) : w.ObjOk Gen.fid_tg3__parse_sampler 104 SamplerC FromJson.sampler := by
  intro m A c q qo lc args op ov S O hv ha
  refine Goal.call (fn := Gen.tg3__parse_sampler) ha rfl rfl ?_
  have a : w.Args (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) 1 2 op ov q qo := ⟨rfl, rfl, rfl, hv⟩
  show Wp _ (frameLocals [0, 1, 2] _) m _
  refine Goal.zero [Sz q qo 0, I q qo 16 0, I q qo 20 0, I q qo 24 0, I q qo 28 0] S O a.hp (by omega)
    (by zero_fds) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r a.hp rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r a.hp rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 10497 r a.hp rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 10497 r a.hp rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  refine Goal.string false "name" r a (by key_lit S) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x0 r => ?_
  norm_run r
  refine Goal.int false "minFilter" (-1) r a (by key_lit S) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x1 r => ?_
  norm_run r
  refine Goal.int false "magFilter" (-1) r a (by key_lit S) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x2 r => ?_
  norm_run r
  refine Goal.int false "wrapS" 10497 r a (by key_lit S) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x3 r => ?_
  norm_run r
  refine Goal.int false "wrapT" 10497 r a (by key_lit S) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x4 r => ?_
  norm_run r
  refine Goal.extras hopt r a rfl (by omega) fun m A c r => ?_
  norm_run r
  refine r.done ⟨x1, x2, x3, x4⟩ (fun m h => ?_) fun _ h => ?_
  · exact ⟨h (I q qo 16 x1) (by fd_mem), h (I q qo 20 x2) (by fd_mem), h (I q qo 24 x3) (by fd_mem),
      h (I q qo 28 x4) (by fd_mem)⟩
  · simp [FromJson.sampler, h]

/-! ### Texture references -/

def texF (q qo : Nat) : List Fd := [I q qo 0 (-1), I q qo 4 0]
def ntexF (q qo : Nat) : List Fd := [D q qo 8 F64.one, I q qo 0 (-1), I q qo 4 0]

theorem init_tex : w.InitOk 148 80 texF := by
  refine InitOk.of (fn := Gen.tg3__init_texture_info) rfl rfl fun {m A c q qo lc} S O h0 => ?_
  refine Goal.zero [I q qo 0 0, I q qo 4 0] S O h0 (by omega) (by zero_fds) fun m A c r => ?_
  norm_run r
  refine Goal.last ?_
  refine Goal.setI32 (-1) r h0 rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  exact Goal.skip ⟨Or.inl rfl, _, _, r⟩

theorem init_ntex : w.InitOk 149 88 ntexF := by
  refine InitOk.of (fn := Gen.tg3__init_normal_texture_info) rfl rfl fun {m A c q qo lc} S O h0 => ?_
  refine Goal.zero [I q qo 0 0, I q qo 4 0, D q qo 8 ⟨0⟩] S O h0 (by omega) (by zero_fds) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r h0 rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.last ?_
  refine Goal.setF64 F64.one r h0 rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  exact Goal.skip ⟨Or.inl rfl, _, _, r⟩

theorem init_otex : w.InitOk 150 88 ntexF := by
  refine InitOk.of (fn := Gen.tg3__init_occlusion_texture_info) rfl rfl fun {m A c q qo lc} S O h0 => ?_
  refine Goal.zero [I q qo 0 0, I q qo 4 0, D q qo 8 ⟨0⟩] S O h0 (by omega) (by zero_fds) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r h0 rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.last ?_
  refine Goal.setF64 F64.one r h0 rfl (by omega) (EvE.const _) fun m A c r => ?_
  norm_run r
  exact Goal.skip ⟨Or.inl rfl, _, _, r⟩

def TexC (q qo : Nat) (x : TextureInfo) (m : Mem) : Prop :=
  I32 q (qo + 0) x.index m ∧ I32 q (qo + 4) x.texCoord m
def NTexC (q qo : Nat) (x : NormalTextureInfo) (m : Mem) : Prop :=
  I32 q (qo + 0) x.index m ∧ I32 q (qo + 4) x.texCoord m ∧ D64 q (qo + 8) x.scale m
def OTexC (q qo : Nat) (x : OcclusionTextureInfo) (m : Mem) : Prop :=
  I32 q (qo + 0) x.index m ∧ I32 q (qo + 4) x.texCoord m ∧ D64 q (qo + 8) x.strength m

theorem textureInfo_ok (hopt : w.Opts) : w.KeyOk 155 80 TexC FromJson.textureInfo := by
  intro m A c q qo lc args op kp ov key S O hv hk ha
  refine Goal.call (fn := Gen.tg3__parse_texture_info) ha rfl rfl ?_
  show Wp _ (frameLocals [0, 1, 2, 3] _) m _
  refine get_var (jo := 1) (jk := 2) S rfl rfl hv hk fun p hp => ?_
  refine Goal.init (j := 3) init_tex S O rfl fun m A c r => ?_
  norm_run r
  refine Goal.needObj r.T.st rfl hp (fun h v => ?_) fun t ht hp => ?_
  · refine r.fin {} (Or.inr ⟨_, rfl⟩) (fun m h => ?_) fun _ _ => by simp [FromJson.textureInfo, ifObj, h]
    exact ⟨h (I q qo 0 (-1)) (by fd_mem), h (I q qo 4 0) (by fd_mem)⟩
  have a : w.Args ((frameLocals [0, 1, 2, 3] [.ptr w.cb 0, op, kp, .ptr q qo]).upd 4 p) 4 3 p t q qo :=
    ⟨rfl, rfl, rfl, hp⟩
  refine Goal.int false "index" (-1) r a (by key_lit S) rfl (by omega) (by fd_mem) (fun _ => EvE.var (i := 2) rfl)
    fun m A c x1 r => ?_
  norm_run r
  refine Goal.int false "texCoord" (0) r a (by key_lit S) rfl (by omega) (by fd_mem) (fun _ => EvE.var (i := 2) rfl)
    fun m A c x2 r => ?_
  norm_run r
  refine Goal.extras hopt r a rfl (by omega) fun m A c r => ?_
  norm_run r
  refine r.done ⟨x1, x2⟩ (fun m h => ?_) fun _ h => ?_
  · exact ⟨h (I q qo 0 x1) (by fd_mem), h (I q qo 4 x2) (by fd_mem)⟩
  · simp [FromJson.textureInfo, ifObj, ht, h]

theorem normalTextureInfo_ok (hopt : w.Opts) : w.KeyOk 156 88 NTexC FromJson.normalTextureInfo := by
  intro m A c q qo lc args op kp ov key S O hv hk ha
  refine Goal.call (fn := Gen.tg3__parse_normal_texture_info) ha rfl rfl ?_
  show Wp _ (frameLocals [0, 1, 2, 3] _) m _
  refine get_var (jo := 1) (jk := 2) S rfl rfl hv hk fun p hp => ?_
  refine Goal.init (j := 3) init_ntex S O rfl fun m A c r => ?_
  norm_run r
  refine Goal.needObj r.T.st rfl hp (fun h v => ?_) fun t ht hp => ?_
  · refine r.fin {} (Or.inr ⟨_, rfl⟩) (fun m h => ?_) fun _ _ => by simp [FromJson.normalTextureInfo, ifObj, h]
    exact ⟨h (I q qo 0 (-1)) (by fd_mem), h (I q qo 4 0) (by fd_mem), h (D q qo 8 F64.one) (by fd_mem)⟩
  have a : w.Args ((frameLocals [0, 1, 2, 3] [.ptr w.cb 0, op, kp, .ptr q qo]).upd 4 p) 4 3 p t q qo :=
    ⟨rfl, rfl, rfl, hp⟩
  refine Goal.int false "index" (-1) r a (by key_lit S) rfl (by omega) (by fd_mem) (fun _ => EvE.var (i := 2) rfl)
    fun m A c x1 r => ?_
  norm_run r
  refine Goal.int false "texCoord" (0) r a (by key_lit S) rfl (by omega) (by fd_mem) (fun _ => EvE.var (i := 2) rfl)
    fun m A c x2 r => ?_
  norm_run r
  refine Goal.double false "scale" F64.one r a (by key_lit S) rfl (by omega) (by fd_mem) (fun _ => EvE.var (i := 2) rfl)
    fun m A c x3 r => ?_
  norm_run r
  refine Goal.extras hopt r a rfl (by omega) fun m A c r => ?_
  norm_run r
  refine r.done ⟨x1, x2, x3⟩ (fun m h => ?_) fun _ h => ?_
  · exact ⟨h (I q qo 0 x1) (by fd_mem), h (I q qo 4 x2) (by fd_mem), h (D q qo 8 x3) (by fd_mem)⟩
  · simp [FromJson.normalTextureInfo, ifObj, ht, h]

theorem occlusionTextureInfo_ok (hopt : w.Opts) : w.KeyOk 157 88 OTexC FromJson.occlusionTextureInfo := by
  intro m A c q qo lc args op kp ov key S O hv hk ha
  refine Goal.call (fn := Gen.tg3__parse_occlusion_texture_info) ha rfl rfl ?_
  show Wp _ (frameLocals [0, 1, 2, 3] _) m _
  refine get_var (jo := 1) (jk := 2) S rfl rfl hv hk fun p hp => ?_
  refine Goal.init (j := 3) init_otex S O rfl fun m A c r => ?_
  norm_run r
  refine Goal.needObj r.T.st rfl hp (fun h v => ?_) fun t ht hp => ?_
  · refine r.fin {} (Or.inr ⟨_, rfl⟩) (fun m h => ?_) fun _ _ => by simp [FromJson.occlusionTextureInfo, ifObj, h]
    exact ⟨h (I q qo 0 (-1)) (by fd_mem), h (I q qo 4 0) (by fd_mem), h (D q qo 8 F64.one) (by fd_mem)⟩
  have a : w.Args ((frameLocals [0, 1, 2, 3] [.ptr w.cb 0, op, kp, .ptr q qo]).upd 4 p) 4 3 p t q qo :=
    ⟨rfl, rfl, rfl, hp⟩
  refine Goal.int false "index" (-1) r a (by key_lit S) rfl (by omega) (by fd_mem) (fun _ => EvE.var (i := 2) rfl)
    fun m A c x1 r => ?_
  norm_run r
  refine Goal.int false "texCoord" (0) r a (by key_lit S) rfl (by omega) (by fd_mem) (fun _ => EvE.var (i := 2) rfl)
    fun m A c x2 r => ?_
  norm_run r
  refine Goal.double false "strength" F64.one r a (by key_lit S) rfl (by omega) (by fd_mem) (fun _ => EvE.var (i := 2) rfl)
    fun m A c x3 r => ?_
  norm_run r
  refine Goal.extras hopt r a rfl (by omega) fun m A c r => ?_
  norm_run r
  refine r.done ⟨x1, x2, x3⟩ (fun m h => ?_) fun _ h => ?_
  · exact ⟨h (I q qo 0 x1) (by fd_mem), h (I q qo 4 x2) (by fd_mem), h (D q qo 8 x3) (by fd_mem)⟩
  · simp [FromJson.occlusionTextureInfo, ifObj, ht, h]

/-! ### Flat objects -/

def TextureC (q qo : Nat) (x : Texture) (m : Mem) : Prop :=
  I32 q (qo + 16) x.sampler m ∧ I32 q (qo + 20) x.source m
def SkinC (q qo : Nat) (x : Skin) (m : Mem) : Prop :=
  I32 q (qo + 16) x.inverseBindMatrices m ∧ I32 q (qo + 20) x.skeleton m ∧ ArrC 4 I32 q (qo + 24) x.joints m

theorem texture_ok (hopt : w.Opts) : w.ObjOk Gen.fid_tg3__parse_texture 96 TextureC FromJson.texture := by
  intro m A c q qo lc args op ov S O hv ha
  refine Goal.call (fn := Gen.tg3__parse_texture) ha rfl rfl ?_
  have a : w.Args (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) 1 2 op ov q qo := ⟨rfl, rfl, rfl, hv⟩
  show Wp _ (frameLocals [0, 1, 2] _) m _
  refine Goal.zero [Sz q qo 0, I q qo 16 0, I q qo 20 0] S O a.hp (by omega)
    (by zero_fds) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r a.hp rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r a.hp rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.string false "name" r a (by key_lit S) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x0 r => ?_
  norm_run r
  refine Goal.int false "sampler" (-1) r a (by key_lit S) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x1 r => ?_
  norm_run r
  refine Goal.int false "source" (-1) r a (by key_lit S) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x2 r => ?_
  norm_run r
  refine Goal.extras hopt r a rfl (by omega) fun m A c r => ?_
  norm_run r
  refine r.done ⟨x1, x2⟩ (fun m h => ?_) fun _ h => ?_
  · exact ⟨h (I q qo 16 x1) (by fd_mem), h (I q qo 20 x2) (by fd_mem)⟩
  · simp [FromJson.texture, h]

theorem skin_ok (hopt : w.Opts) : w.ObjOk Gen.fid_tg3__parse_skin 112 SkinC FromJson.skin := by
  intro m A c q qo lc args op ov S O hv ha
  refine Goal.call (fn := Gen.tg3__parse_skin) ha rfl rfl ?_
  have a : w.Args (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) 1 2 op ov q qo := ⟨rfl, rfl, rfl, hv⟩
  show Wp _ (frameLocals [0, 1, 2] _) m _
  refine Goal.zero [Sz q qo 0, I q qo 16 0, I q qo 20 0, Az q qo 24] S O a.hp (by omega)
    (by zero_fds) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r a.hp rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r a.hp rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.string false "name" r a (by key_lit S) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x0 r => ?_
  norm_run r
  refine Goal.int false "inverseBindMatrices" (-1) r a (by key_lit S) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x1 r => ?_
  norm_run r
  refine Goal.int false "skeleton" (-1) r a (by key_lit S) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x2 r => ?_
  norm_run r
  refine Goal.ints true "joints" r a (by key_lit S) rfl rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x3 r => ?_
  norm_run r
  refine Goal.extras hopt r a rfl (by omega) fun m A c r => ?_
  norm_run r
  refine r.done ⟨x1, x2, x3⟩ (fun m h => ?_) fun _ h => ?_
  · exact ⟨h (I q qo 16 x1) (by fd_mem), h (I q qo 20 x2) (by fd_mem),
      h ⟨24, 12, ArrC 4 I32 q (qo + 24) x3⟩ (by fd_mem)⟩
  · simp [FromJson.skin, h]

/-! ### Optional parts -/

def ImageC (q qo : Nat) (x : Image) (m : Mem) : Prop := I32 q (qo + 56) x.bufferView m
def AudioSourceC (q qo : Nat) (x : AudioSource) (m : Mem) : Prop := I32 q (qo + 32) x.bufferView m
def BufferViewC (q qo : Nat) (x : BufferView) (m : Mem) : Prop :=
  I32 q (qo + 16) x.buffer m ∧ U64 q (qo + 24) x.byteOffset m ∧ U64 q (qo + 32) x.byteLength m ∧
    At m q (qo + 40) (encodeLE 4 x.byteStride.toNat) ∧ I32 q (qo + 44) x.target m
def ChannelC (q qo : Nat) (x : AnimationChannel) (m : Mem) : Prop :=
  I32 q (qo + 0) x.sampler m ∧ I32 q (qo + 8) x.targetNode m ∧ StrC q (qo + 16) x.path m
def ASamplerC (q qo : Nat) (x : AnimationSampler) (m : Mem) : Prop :=
  I32 q (qo + 0) x.input m ∧ I32 q (qo + 4) x.output m ∧ StrC q (qo + 8) x.interpolation m
def SceneC (q qo : Nat) (x : Scene) (m : Mem) : Prop :=
  ArrC 4 I32 q (qo + 16) x.nodes m ∧ ArrC 4 I32 q (qo + 32) x.audioEmitters m
def LightC (q qo : Nat) (x : Light) (m : Mem) : Prop :=
  StrC q (qo + 48) x.type m ∧ D64 q (qo + 64) x.range m
def EmitterC (q qo : Nat) (x : AudioEmitter) (m : Mem) : Prop := I32 q (qo + 184) x.source m
def UnitC (q qo : Nat) (x : Unit) (m : Mem) : Prop := True

theorem image_ok (hopt : w.Opts) : w.ObjOk Gen.fid_tg3__parse_image 176 ImageC FromJson.image := by
  intro m A c q qo lc args op ov S O hv ha
  refine Goal.call (fn := Gen.tg3__parse_image) ha rfl rfl ?_
  have a : w.Args (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) 1 2 op ov q qo := ⟨rfl, rfl, rfl, hv⟩
  show Wp _ (frameLocals [0, 1, 2] _) m _
  refine Goal.zero [Sz q qo 0, Sz q qo 80, Sz q qo 64, I q qo 16 0, I q qo 20 0, I q qo 24 0, I q qo 28 0, I q qo 32 0, I q qo 56 0] S O a.hp (by omega)
    (by zero_fds) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r a.hp rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r a.hp rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r a.hp rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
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
  refine Goal.string false "uri" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x1 r => ?_
  norm_run r
  refine Goal.string false "mimeType" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x2 r => ?_
  norm_run r
  refine Goal.int false "bufferView" (-1) r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x3 r => ?_
  norm_run r
  obtain ⟨n, hn⟩ := ctx_i32 (a := 16) (b := 192) r.T.st a.h0 (by omega)
  refine Goal.part (β := Unit) r (fun lc => w.Args lc 1 2 op ov q qo) (fun _ => [I q qo 56 x3]) (fun _ => _)
    (Goal.ite hn (truthy_i32 _) (fun _ => Goal.last ?_) fun _ => Goal.partEnd () r a (by fds_sub) id)
    fun lc m A c _ a r => ?_
  norm_run r
  · refine Goal.setI32 1 r a.hp rfl (by omega) (EvE.const _) fun m A c r => ?_
    norm_run r
    exact Goal.partEnd () r a (by fds_sub) id
  refine Goal.extras hopt r a rfl (by omega) fun m A c r => ?_
  norm_run r
  refine r.done ⟨x3⟩ (fun m h => ?_) fun _ h => ?_
  · exact h (I q qo 56 x3) (by fd_mem)
  · simp [FromJson.image, h]

theorem audioSource_ok (hopt : w.Opts) : w.ObjOk Gen.fid_tg3__parse_audio_source 128 AudioSourceC FromJson.audioSource := by
  intro m A c q qo lc args op ov S O hv ha
  refine Goal.call (fn := Gen.tg3__parse_audio_source) ha rfl rfl ?_
  have a : w.Args (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) 1 2 op ov q qo := ⟨rfl, rfl, rfl, hv⟩
  show Wp _ (frameLocals [0, 1, 2] _) m _
  refine Goal.zero [Sz q qo 0, Sz q qo 16, Sz q qo 40, I q qo 32 0] S O a.hp (by omega)
    (by zero_fds) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r a.hp rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.string false "name" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x0 r => ?_
  norm_run r
  refine Goal.string false "uri" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x1 r => ?_
  norm_run r
  refine Goal.int false "bufferView" (-1) r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x3 r => ?_
  norm_run r
  refine Goal.string false "mimeType" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x2 r => ?_
  norm_run r
  refine Goal.extras hopt r a rfl (by omega) fun m A c r => ?_
  norm_run r
  refine r.done ⟨x3⟩ (fun m h => ?_) fun _ h => ?_
  · exact h (I q qo 32 x3) (by fd_mem)
  · simp [FromJson.audioSource, h]

theorem file_ok (hopt : w.Opts) : w.ObjOk Gen.fid_tg3__parse_file 104 UnitC FromJson.file := by
  intro m A c q qo lc args op ov S O hv ha
  refine Goal.call (fn := Gen.tg3__parse_file) ha rfl rfl ?_
  have a : w.Args (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) 1 2 op ov q qo := ⟨rfl, rfl, rfl, hv⟩
  show Wp _ (frameLocals [0, 1, 2] _) m _
  refine Goal.zero [Sz q qo 0, Sz q qo 16] S O a.hp (by omega)
    (by zero_fds) fun m A c r => ?_
  norm_run r
  refine Goal.string false "uri" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x0 r => ?_
  norm_run r
  refine Goal.string false "mimeType" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x1 r => ?_
  norm_run r
  refine Goal.extras hopt r a rfl (by omega) fun m A c r => ?_
  norm_run r
  refine r.done () (fun m h => ?_) fun _ h => ?_
  · exact trivial
  · simp [FromJson.file, h]

theorem animationSampler_ok (hopt : w.Opts) : w.ObjOk Gen.fid_tg3__parse_animation_sampler 96 ASamplerC FromJson.animationSampler := by
  intro m A c q qo lc args op ov S O hv ha
  refine Goal.call (fn := Gen.tg3__parse_animation_sampler) ha rfl rfl ?_
  have a : w.Args (frameLocals [0, 1, 2] [.ptr w.cb 0, op, .ptr q qo]) 1 2 op ov q qo := ⟨rfl, rfl, rfl, hv⟩
  show Wp _ (frameLocals [0, 1, 2] _) m _
  refine Goal.zero [I q qo 0 0, I q qo 4 0, Sz q qo 8] S O a.hp (by omega)
    (by zero_fds) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r a.hp rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.setI32 (-1) r a.hp rfl (by omega) (EvE.un (EvE.const _) rfl) fun m A c r => ?_
  norm_run r
  refine Goal.int true "input" (-1) r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x0 r => ?_
  norm_run r
  refine Goal.int true "output" (-1) r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x1 r => ?_
  norm_run r
  refine Goal.string false "interpolation" r a (by key_lit r.T.st) rfl (by omega) (by fd_mem) (fun _ => EvE.const _)
    fun m A c x2 r => ?_
  norm_run r
  refine Goal.strDefault (dflt := str "LINEAR") r a.h0 a.hp rfl (by omega) (by fd_mem) (by decide) (by decide) (by decide)
    fun m A c x3 r => ?_
  norm_run r
  refine Goal.extras hopt r a rfl (by omega) fun m A c r => ?_
  norm_run r
  refine r.done ⟨x0, x1, x3⟩ (fun m h => ?_) fun _ h => ?_
  · exact ⟨h (I q qo 0 x0) (by fd_mem), h (I q qo 4 x1) (by fd_mem), h ⟨8, 16, StrC q (qo + 8) x3⟩ (by fd_mem)⟩
  · simp [FromJson.animationSampler, h]

end World
end GlTF.C.Proofs
