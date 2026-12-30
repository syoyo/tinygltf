import GlTF.C.Proofs.T7AddSection
import GlTF.C.Proofs.T7Emitter
import GlTF.C.Proofs.T7Light
import GlTF.C.Proofs.T7Accessor
import GlTF.C.Proofs.T7BufferView
import GlTF.C.Proofs.T7ModelBuffer
import GlTF.C.Proofs.T7Skin

/-! Fourteen direct record arrays and three extension arrays in the model writer. -/
namespace GlTF.C.Proofs.Convert.Record.Model
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

variable {m : Mem} {p : Val} {b depth fuel wd images buffers : Nat} {v : Write.WModel}

def bufferKind : Kind := ⟨331,40,128,1152⟩
def viewKind : Kind := ⟨332,56,128,1173⟩
def accessorKind : Kind := ⟨333,8,416,1196⟩
def meshKind : Kind := ⟨351,88,120,1214⟩
def nodeKind : Kind := ⟨352,104,376,5950⟩
def materialKind : Kind := ⟨346,72,696,1232⟩
def textureKind : Kind := ⟨342,120,96,6369⟩
def samplerKind : Kind := ⟨341,168,104,1269⟩
def imageKind : Kind := ⟨340,136,176,6378⟩
def skinKind : Kind := ⟨353,152,112,1285⟩
def animationKind : Kind := ⟨358,24,120,1349⟩
def cameraKind : Kind := ⟨361,184,312,1251⟩
def sceneKind : Kind := ⟨362,200,120,6385⟩
def fileKind : Kind := ⟨344,264,104,6357⟩

def lightKind : Kind := ⟨364,216,232,1330⟩
def sourceKind : Kind := ⟨343,248,128,6264⟩
def emitterKind : Kind := ⟨366,232,264,5956⟩

def layout (depth images buffers : Nat) : Scratch :=
  ⟨stackSlot (depth+1),stackSlot (depth+2),images,buffers⟩

structure Source (m : Mem) (p : Val) (b depth fuel wd images buffers : Nat) (v : Write.WModel)
    : Prop extends Metadata m p fuel v where
  bufferSection : SectionInput (context m p b depth wd images buffers) bufferKind
    (Series.rows m fuel (fun n q f => ModelBuffer.Source n q f buffers) (Write.wBuffer (buffers != 0))) (v.buffers.map (Write.wBuffer (buffers != 0)))
  bufferViews : SectionInput (context m p b depth wd images buffers) viewKind
    (Series.rows m fuel View.Source (Write.wBufferView (wd != 0))) (v.bufferViews.map (Write.wBufferView (wd != 0)))
  accessors : SectionInput (context m p b depth wd images buffers) accessorKind
    (Series.rows m fuel Accessor.Source (Write.wAccessor (wd != 0))) (v.accessors.map (Write.wAccessor (wd != 0)))
  meshes : SectionInput (context m p b depth wd images buffers) meshKind
    (Series.rows m fuel Mesh.Source (Write.wMesh (wd != 0))) (v.meshes.map (Write.wMesh (wd != 0)))
  nodes : SectionInput (context m p b depth wd images buffers) nodeKind
    (Series.rows m fuel Node.Source (Write.wNode (wd != 0))) (v.nodes.map (Write.wNode (wd != 0)))
  materials : SectionInput (context m p b depth wd images buffers) materialKind
    (Series.rows m fuel Material.Source (Write.wMaterial (wd != 0))) (v.materials.map (Write.wMaterial (wd != 0)))
  textures : SectionInput (context m p b depth wd images buffers) textureKind
    (Series.rows m fuel TextureRecord.Source Write.wTexture) (v.textures.map Write.wTexture)
  samplers : SectionInput (context m p b depth wd images buffers) samplerKind
    (Series.rows m fuel Sampler.Source (Write.wSampler (wd != 0))) (v.samplers.map (Write.wSampler (wd != 0)))
  imageSection : SectionInput (context m p b depth wd images buffers) imageKind
    (Series.rows m fuel Image.Source Write.wImage) (v.images.map Write.wImage)
  skins : SectionInput (context m p b depth wd images buffers) skinKind
    (Series.rows m fuel Skin.Source Write.wSkin) (v.skins.map Write.wSkin)
  animations : SectionInput (context m p b depth wd images buffers) animationKind
    (Series.rows m fuel Animation.Source Write.wAnimation) (v.animations.map Write.wAnimation)
  cameras : SectionInput (context m p b depth wd images buffers) cameraKind
    (Series.rows m fuel Camera.Source Write.wCamera) (v.cameras.map Write.wCamera)
  scenes : SectionInput (context m p b depth wd images buffers) sceneKind
    (Series.rows m fuel Scene.Source Write.wScene) (v.scenes.map Write.wScene)
  files : SectionInput (context m p b depth wd images buffers) fileKind
    (Series.rows m fuel FileRecord.Source Write.wFile) (v.files.map Write.wFile)
  lights : SectionInput (context m p b depth wd images buffers) lightKind
    (Series.rows m fuel Light.Source (Write.wLight (wd != 0))) (v.lights.map (Write.wLight (wd != 0)))
  lightRoom : OverlayRoom (Write.rawExts v.ext) "KHR_lights_punctual"
  audioSources : SectionInput (context m p b depth wd images buffers) sourceKind
    (Series.rows m fuel AudioSource.Source Write.wAudioSource) (v.audioSources.map Write.wAudioSource)
  sourceRoom : OverlayRoom (Write.addExt "KHR_lights_punctual" "lights" (Write.oList (Write.wLight (wd != 0)) v.lights)
    (Write.rawExts v.ext)) "KHR_audio"
  audioEmitters : SectionInput (context m p b depth wd images buffers) emitterKind
    (Series.rows m fuel Emitter.Source (Write.wAudioEmitter (wd != 0))) (v.audioEmitters.map (Write.wAudioEmitter (wd != 0)))
  emitterRoom : OverlayRoom (Write.addExt "KHR_audio" "sources" (Write.oList Write.wAudioSource v.audioSources)
    (Write.addExt "KHR_lights_punctual" "lights" (Write.oList (Write.wLight (wd != 0)) v.lights)
    (Write.rawExts v.ext))) "KHR_audio"

theorem bufferWriter (lit : m 4096 = some Gen.literals) (room : depth+fuel+9 ≤ 65536) :
    Writer (context m p b depth wd images buffers) (layout depth images buffers) bufferKind
      (Series.rows m fuel (fun n q f => ModelBuffer.Source n q f buffers) (Write.wBuffer (buffers != 0))) := by
  intro q val n l rep rd st cell ev
  obtain ⟨x,rfl,src⟩ := rep
  have now : n 4096 = some Gen.literals := (rd 4096 (by decide) (by simp [context,lit])).trans lit
  exact ModelBuffer.call_buffer (src rd) now st (by simp [context]; omega) cell ev

theorem viewWriter (lit : m 4096 = some Gen.literals) (room : depth+fuel+9 ≤ 65536) :
    Writer (context m p b depth wd images buffers) (layout depth images buffers) viewKind
      (Series.rows m fuel View.Source (Write.wBufferView (wd != 0))) := by
  intro q val n l rep rd st cell ev
  obtain ⟨x,rfl,src⟩ := rep
  have now : n 4096 = some Gen.literals := (rd 4096 (by decide) (by simp [context,lit])).trans lit
  exact View.call_view (src rd) now st (by simp [context]; omega) cell ev

theorem accessorWriter (lit : m 4096 = some Gen.literals) (room : depth+fuel+9 ≤ 65536) :
    Writer (context m p b depth wd images buffers) (layout depth images buffers) accessorKind
      (Series.rows m fuel Accessor.Source (Write.wAccessor (wd != 0))) := by
  intro q val n l rep rd st cell ev
  obtain ⟨x,rfl,src⟩ := rep
  have now : n 4096 = some Gen.literals := (rd 4096 (by decide) (by simp [context,lit])).trans lit
  exact Accessor.call_accessor (src rd) now st (by simp [context]; omega) cell ev

theorem meshWriter (lit : m 4096 = some Gen.literals) (room : depth+fuel+9 ≤ 65536) :
    Writer (context m p b depth wd images buffers) (layout depth images buffers) meshKind
      (Series.rows m fuel Mesh.Source (Write.wMesh (wd != 0))) := by
  intro q val n l rep rd st cell ev
  obtain ⟨x,rfl,src⟩ := rep
  have now : n 4096 = some Gen.literals := (rd 4096 (by decide) (by simp [context,lit])).trans lit
  exact Mesh.call_mesh (src rd) now st (by simp [context]; omega) cell ev

theorem nodeWriter (lit : m 4096 = some Gen.literals) (room : depth+fuel+9 ≤ 65536) :
    Writer (context m p b depth wd images buffers) (layout depth images buffers) nodeKind
      (Series.rows m fuel Node.Source (Write.wNode (wd != 0))) := by
  intro q val n l rep rd st cell ev
  obtain ⟨x,rfl,src⟩ := rep
  have now : n 4096 = some Gen.literals := (rd 4096 (by decide) (by simp [context,lit])).trans lit
  exact Node.call_node (src rd) now st (by simp [context]; omega) cell ev

theorem materialWriter (lit : m 4096 = some Gen.literals) (room : depth+fuel+9 ≤ 65536) :
    Writer (context m p b depth wd images buffers) (layout depth images buffers) materialKind
      (Series.rows m fuel Material.Source (Write.wMaterial (wd != 0))) := by
  intro q val n l rep rd st cell ev
  obtain ⟨x,rfl,src⟩ := rep
  have now : n 4096 = some Gen.literals := (rd 4096 (by decide) (by simp [context,lit])).trans lit
  exact Material.call_material (src rd) now st (by simp [context]; omega) cell ev

theorem textureWriter (lit : m 4096 = some Gen.literals) (room : depth+fuel+9 ≤ 65536) :
    Writer (context m p b depth wd images buffers) (layout depth images buffers) textureKind
      (Series.rows m fuel TextureRecord.Source Write.wTexture) := by
  intro q val n l rep rd st cell ev
  obtain ⟨x,rfl,src⟩ := rep
  have now : n 4096 = some Gen.literals := (rd 4096 (by decide) (by simp [context,lit])).trans lit
  exact TextureRecord.call_texture (src rd) now st (by simp [context]; omega) cell ev

theorem samplerWriter (lit : m 4096 = some Gen.literals) (room : depth+fuel+9 ≤ 65536) :
    Writer (context m p b depth wd images buffers) (layout depth images buffers) samplerKind
      (Series.rows m fuel Sampler.Source (Write.wSampler (wd != 0))) := by
  intro q val n l rep rd st cell ev
  obtain ⟨x,rfl,src⟩ := rep
  have now : n 4096 = some Gen.literals := (rd 4096 (by decide) (by simp [context,lit])).trans lit
  exact Sampler.call_sampler (src rd) now st (by simp [context]; omega) cell ev

theorem imageWriter (lit : m 4096 = some Gen.literals) (room : depth+fuel+9 ≤ 65536) :
    Writer (context m p b depth wd images buffers) (layout depth images buffers) imageKind
      (Series.rows m fuel Image.Source Write.wImage) := by
  intro q val n l rep rd st cell ev
  obtain ⟨x,rfl,src⟩ := rep
  have now : n 4096 = some Gen.literals := (rd 4096 (by decide) (by simp [context,lit])).trans lit
  exact Image.call_image (src rd) now st (by simp [context]; omega) cell ev

theorem skinWriter (lit : m 4096 = some Gen.literals) (room : depth+fuel+9 ≤ 65536) :
    Writer (context m p b depth wd images buffers) (layout depth images buffers) skinKind
      (Series.rows m fuel Skin.Source Write.wSkin) := by
  intro q val n l rep rd st cell ev
  obtain ⟨x,rfl,src⟩ := rep
  have now : n 4096 = some Gen.literals := (rd 4096 (by decide) (by simp [context,lit])).trans lit
  exact Skin.call_skin (src rd) now st (by simp [context]; omega) cell ev

theorem animationWriter (lit : m 4096 = some Gen.literals) (room : depth+fuel+9 ≤ 65536) :
    Writer (context m p b depth wd images buffers) (layout depth images buffers) animationKind
      (Series.rows m fuel Animation.Source Write.wAnimation) := by
  intro q val n l rep rd st cell ev
  obtain ⟨x,rfl,src⟩ := rep
  have now : n 4096 = some Gen.literals := (rd 4096 (by decide) (by simp [context,lit])).trans lit
  exact Animation.call_animation (src rd) now st (by simp [context]; omega) cell ev

theorem cameraWriter (lit : m 4096 = some Gen.literals) (room : depth+fuel+9 ≤ 65536) :
    Writer (context m p b depth wd images buffers) (layout depth images buffers) cameraKind
      (Series.rows m fuel Camera.Source Write.wCamera) := by
  intro q val n l rep rd st cell ev
  obtain ⟨x,rfl,src⟩ := rep
  have now : n 4096 = some Gen.literals := (rd 4096 (by decide) (by simp [context,lit])).trans lit
  exact Camera.call_camera (src rd) now st (by simp [context]; omega) cell ev

theorem sceneWriter (lit : m 4096 = some Gen.literals) (room : depth+fuel+9 ≤ 65536) :
    Writer (context m p b depth wd images buffers) (layout depth images buffers) sceneKind
      (Series.rows m fuel Scene.Source Write.wScene) := by
  intro q val n l rep rd st cell ev
  obtain ⟨x,rfl,src⟩ := rep
  have now : n 4096 = some Gen.literals := (rd 4096 (by decide) (by simp [context,lit])).trans lit
  exact Scene.call_scene (src rd) now st (by simp [context]; omega) cell ev

theorem fileWriter (lit : m 4096 = some Gen.literals) (room : depth+fuel+9 ≤ 65536) :
    Writer (context m p b depth wd images buffers) (layout depth images buffers) fileKind
      (Series.rows m fuel FileRecord.Source Write.wFile) := by
  intro q val n l rep rd st cell ev
  obtain ⟨x,rfl,src⟩ := rep
  have now : n 4096 = some Gen.literals := (rd 4096 (by decide) (by simp [context,lit])).trans lit
  exact FileRecord.call_file (src rd) now st (by simp [context]; omega) cell ev

theorem lightWriter (lit : m 4096 = some Gen.literals) (room : depth+fuel+9 ≤ 65536) :
    Writer (context m p b depth wd images buffers) (layout depth images buffers) lightKind
      (Series.rows m fuel Light.Source (Write.wLight (wd != 0))) := by
  intro q val n l rep rd st cell ev
  obtain ⟨x,rfl,src⟩ := rep
  have now : n 4096 = some Gen.literals := (rd 4096 (by decide) (by simp [context,lit])).trans lit
  exact Light.call_light (src rd) now st (by simp [context]; omega) cell ev

theorem sourceWriter (lit : m 4096 = some Gen.literals) (room : depth+fuel+9 ≤ 65536) :
    Writer (context m p b depth wd images buffers) (layout depth images buffers) sourceKind
      (Series.rows m fuel AudioSource.Source Write.wAudioSource) := by
  intro q val n l rep rd st cell ev
  obtain ⟨x,rfl,src⟩ := rep
  have now : n 4096 = some Gen.literals := (rd 4096 (by decide) (by simp [context,lit])).trans lit
  exact AudioSource.call_audio_source (src rd) now st (by simp [context]; omega) cell ev

theorem emitterWriter (lit : m 4096 = some Gen.literals) (room : depth+fuel+9 ≤ 65536) :
    Writer (context m p b depth wd images buffers) (layout depth images buffers) emitterKind
      (Series.rows m fuel Emitter.Source (Write.wAudioEmitter (wd != 0))) := by
  intro q val n l rep rd st cell ev
  obtain ⟨x,rfl,src⟩ := rep
  have now : n 4096 = some Gen.literals := (rd 4096 (by decide) (by simp [context,lit])).trans lit
  exact Emitter.call_emitter (src rd) now st (by simp [context]; omega) cell ev

theorem run (src : Source m p b depth fuel wd images buffers v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+9 ≤ 65536) (cell : Cell m b) :
    Result m b (frameLocals [0,1,2,3,4] (inputs p b wd images buffers))
      Gen.tg3__serialize_model.body (Write.toJson (wd != 0) (buffers != 0) v) := by
  rw [translated,Write.toJson]
  have slots : Slots (context m p b depth wd images buffers) (layout depth images buffers) :=
    ⟨rfl,rfl,rfl,by simp [layout,stackSlot]⟩
  have k0 : key m bufferKind.key "buffers" := by apply keyOf lit <;> first | rfl | decide
  have k1 : key m viewKind.key "bufferViews" := by apply keyOf lit <;> first | rfl | decide
  have k2 : key m accessorKind.key "accessors" := by apply keyOf lit <;> first | rfl | decide
  have k3 : key m meshKind.key "meshes" := by apply keyOf lit <;> first | rfl | decide
  have k4 : key m nodeKind.key "nodes" := by apply keyOf lit <;> first | rfl | decide
  have k5 : key m materialKind.key "materials" := by apply keyOf lit <;> first | rfl | decide
  have k6 : key m textureKind.key "textures" := by apply keyOf lit <;> first | rfl | decide
  have k7 : key m samplerKind.key "samplers" := by apply keyOf lit <;> first | rfl | decide
  have k8 : key m imageKind.key "images" := by apply keyOf lit <;> first | rfl | decide
  have k9 : key m skinKind.key "skins" := by apply keyOf lit <;> first | rfl | decide
  have k10 : key m animationKind.key "animations" := by apply keyOf lit <;> first | rfl | decide
  have k11 : key m cameraKind.key "cameras" := by apply keyOf lit <;> first | rfl | decide
  have k12 : key m sceneKind.key "scenes" := by apply keyOf lit <;> first | rfl | decide
  have k13 : key m fileKind.key "files" := by apply keyOf lit <;> first | rfl | decide
  refine prefixRun src.toMetadata lit st (by omega) cell wd images buffers ?_
  refine sectionTail (k := bufferKind) (xs := v.buffers) (f := (Write.wBuffer (buffers != 0))) slots k0 src.bufferSection
    (bufferWriter lit room) (by unfold header; recordKeys) (by simp [header]) ?_
  refine sectionTail (k := viewKind) (xs := v.bufferViews) (f := (Write.wBufferView (wd != 0))) slots k1 src.bufferViews
    (viewWriter lit room) (by unfold header; recordKeys) (by simp [add,header]) ?_
  refine sectionTail (k := accessorKind) (xs := v.accessors) (f := (Write.wAccessor (wd != 0))) slots k2 src.accessors
    (accessorWriter lit room) (by unfold header; recordKeys) (by simp [add,header]) ?_
  refine sectionTail (k := meshKind) (xs := v.meshes) (f := (Write.wMesh (wd != 0))) slots k3 src.meshes
    (meshWriter lit room) (by unfold header; recordKeys) (by simp [add,header]) ?_
  refine sectionTail (k := nodeKind) (xs := v.nodes) (f := (Write.wNode (wd != 0))) slots k4 src.nodes
    (nodeWriter lit room) (by unfold header; recordKeys) (by simp [add,header]) ?_
  refine sectionTail (k := materialKind) (xs := v.materials) (f := (Write.wMaterial (wd != 0))) slots k5 src.materials
    (materialWriter lit room) (by unfold header; recordKeys) (by simp [add,header]) ?_
  refine sectionTail (k := textureKind) (xs := v.textures) (f := Write.wTexture) slots k6 src.textures
    (textureWriter lit room) (by unfold header; recordKeys) (by simp [add,header]) ?_
  refine sectionTail (k := samplerKind) (xs := v.samplers) (f := (Write.wSampler (wd != 0))) slots k7 src.samplers
    (samplerWriter lit room) (by unfold header; recordKeys) (by simp [add,header]) ?_
  refine sectionTail (k := imageKind) (xs := v.images) (f := Write.wImage) slots k8 src.imageSection
    (imageWriter lit room) (by unfold header; recordKeys) (by simp [add,header]) ?_
  refine sectionTail (k := skinKind) (xs := v.skins) (f := Write.wSkin) slots k9 src.skins
    (skinWriter lit room) (by unfold header; recordKeys) (by simp [add,header]) ?_
  refine sectionTail (k := animationKind) (xs := v.animations) (f := Write.wAnimation) slots k10 src.animations
    (animationWriter lit room) (by unfold header; recordKeys) (by simp [add,header]) ?_
  refine sectionTail (k := cameraKind) (xs := v.cameras) (f := Write.wCamera) slots k11 src.cameras
    (cameraWriter lit room) (by unfold header; recordKeys) (by simp [add,header]) ?_
  refine sectionTail (k := sceneKind) (xs := v.scenes) (f := Write.wScene) slots k12 src.scenes
    (sceneWriter lit room) (by unfold header; recordKeys) (by simp [add,header]) ?_
  refine sectionTail (k := fileKind) (xs := v.files) (f := Write.wFile) slots k13 src.files
    (fileWriter lit room) (by unfold header; recordKeys) (by simp [add,header]) ?_
  refine modelExtras (e := v.ext) (fuel := fuel) (by simp [context]; omega) lit src.ext
    (by simp [add,header]) (by unfold header; recordKeys) (by unfold header; recordKeys)
    (by unfold header; recordKeys) ?_
  have lightName : key m 5526 "KHR_lights_punctual" := by apply keyOf lit <;> first | rfl | decide
  have lightKey : key m lightKind.key "lights" := by apply keyOf lit <;> first | rfl | decide
  refine extensionTail (k := lightKind) (vs := v.lights) (f := (Write.wLight (wd != 0))) slots
    (by simp [context]; omega) lit lightName lightKey src.lights (lightWriter lit room)
    src.lightRoom (by unfold header; recordKeys) (by simp [add,header]) ?_
  have sourceName : key m 5546 "KHR_audio" := by apply keyOf lit <;> first | rfl | decide
  have sourceKey : key m sourceKind.key "sources" := by apply keyOf lit <;> first | rfl | decide
  refine extensionTail (k := sourceKind) (vs := v.audioSources) (f := Write.wAudioSource) slots
    (by simp [context]; omega) lit sourceName sourceKey src.audioSources (sourceWriter lit room)
    src.sourceRoom (by unfold header; recordKeys) (by simp [add,header]) ?_
  have emitterName : key m 5546 "KHR_audio" := by apply keyOf lit <;> first | rfl | decide
  have emitterKey : key m emitterKind.key "emitters" := by apply keyOf lit <;> first | rfl | decide
  refine extensionTail (k := emitterKind) (vs := v.audioEmitters) (f := (Write.wAudioEmitter (wd != 0))) slots
    (by simp [context]; omega) lit emitterName emitterKey src.audioEmitters (emitterWriter lit room)
    src.emitterRoom (by unfold header; recordKeys) (by simp [add,header]) ?_
  exact finish_ok (Nat.ne_of_lt cell.2.1)

theorem call_model {l : Locals} {args : List Expr} {d : Nat}
    (src : Source m p b depth fuel wd images buffers v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+9 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args (inputs p b wd images buffers)) :
    Called m depth b l d 367 args (Write.toJson (wd != 0) (buffers != 0) v) :=
  call (fn := Gen.tg3__serialize_model) st cell ev rfl rfl (run src lit st room cell)

theorem callFunc_model (src : Source m p b depth fuel wd images buffers v)
    (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+9 ≤ 65536) (cell : Cell m b) :
    ∃ out ok K, (∀ n, K ≤ n → callFunc Gen.prog n 367 (inputs p b wd images buffers)
      m = .ok (some (status ok),out)) ∧ Post m out b (Write.toJson (wd != 0) (buffers != 0) v) ok := by
  obtain ⟨_,out,ok,ex,post⟩ := run src lit st room cell
  obtain ⟨K,result⟩ := callFunc_of_ExS (fn := Gen.tg3__serialize_model) (f := 367)
    (args := inputs p b wd images buffers) rfl rfl ex
  exact ⟨out,ok,K,result,post⟩

end GlTF.C.Proofs.Convert.Record.Model
