import GlTF.C.Proofs.T7Series
import GlTF.C.Proofs.T7Camera

/-! Animation channel targets, channels, and both animation arrays. -/
namespace GlTF.C.Proofs.Convert.Record
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

variable {m : Mem} {p : Val} {b depth fuel wd : Nat} {l : Locals} {args : List Expr} {d : Nat}

namespace Target
variable {v : Write.WChannel}

def doc (v : Write.WChannel) :=
  Write.mk ([("node", Write.oIdx v.core.targetNode), ("path", some (.string v.core.path))] ++
    Write.extMembers v.targetExt)

structure Source (m : Mem) (p : Val) (fuel : Nat) (v : Write.WChannel) : Prop where
  node : Load m p (intE IntTy.i32 (.field (get 8) 0)) (.int IntTy.i32 (wrap32 v.core.targetNode))
  path : StringAt m p (.field (get 8) 8) v.core.path
  ext : ExtAt m p fuel (.field (get 8) 24) v.targetExt

theorem run (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+3 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_channel_target.body (doc v) := by
  let c : Ctx := {orig := m,p,b,depth,wd}
  let l := frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0]
  have vars : Vars c l := ⟨rfl,rfl,rfl,by simp [c],by simp [c],.inl rfl⟩
  have cap : c.depth < 65536 := by simp [c]; omega
  have node : key m 5721 "node" := by apply keyOf lit <;> first | rfl | decide
  have path : key m 5752 "path" := by apply keyOf lit <;> first | rfl | decide
  refine start vars st cell (fun _ _ _ _ _ => rfl) (by simp [Temp,c]) initial ?_
  refine indexTail (fs := []) cap node src.node (by decide) (by decide) ?_
  refine thenStep (requiredStep cap path src.path (by recordKeys) (by recordSize)) ?_
  exact extras (Nat.ne_of_lt cell.2.1) room (Keys.ofLiterals lit).ext src.ext
    (by recordSize) (by recordKeys) (by recordKeys) (by recordKeys)

theorem call_target (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+3 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.i32 wd,.ptr b 0]) :
    Called m depth b l d 369 args (doc v) :=
  call (fn := Gen.tg3__serialize_channel_target) st cell ev rfl rfl (run src lit st room cell wd)

end Target

namespace Channel
variable {v : Write.WChannel}

structure Source (m : Mem) (p : Val) (fuel : Nat) (v : Write.WChannel) : Prop where
  sampler : Load m p (load32 0) (.int IntTy.i32 (wrap32 v.core.sampler))
  target : ∀ {n}, Reads m n → Target.Source n p fuel v
  ext : ExtAt m p fuel (get 104) v.ext

theorem run (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+4 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_channel.body (Write.wChannel v) := by
  let c := withSlot m p b depth wd
  have cap : c.depth < 65536 := by simp [c,withSlot]; omega
  have room' : c.depth+fuel+3 ≤ 65536 := by simp [c,withSlot]; omega
  have ky : key m 4878 "target" := by apply keyOf lit <;> first | rfl | decide
  have child : Child c 369 (Target.doc v) := by
    intro n _ _ _ _ rd stack tmp ev
    exact Target.call_target (src.target rd)
      ((rd 4096 (by decide) (by simp [c,withSlot,lit])).trans lit) stack room' tmp ev
  refine startSlot st (by omega) cell (i32Step (c := c) (fs := []) cap (samplerKey lit)
    src.sampler (by decide) (by decide)) ?_
  refine thenChild (t := stackSlot depth) rfl ky (by recordKeys) (by recordSize) child ?_
  exact extras (Nat.ne_of_lt cell.2.1) room' (Keys.ofLiterals lit).ext src.ext
    (by recordSize) (by recordKeys) (by recordKeys) (by recordKeys)

theorem call_channel (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+4 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.i32 wd,.ptr b 0]) :
    Called m depth b l d 354 args (Write.wChannel v) :=
  call (fn := Gen.tg3__serialize_channel) st cell ev rfl rfl (run src lit st room cell wd)

end Channel

namespace Series
def rows {α : Type} (m : Mem) (fuel : Nat) (rep : Mem → Val → Nat → α → Prop)
    (f : α → Value) (p : Val) (v : Value) :=
  ∃ x, v = f x ∧ ∀ {n}, Reads m n → rep n p fuel x

def listAt {α : Type} (m : Mem) (p : Val) (fuel off stride : Nat)
    (rep : Mem → Val → Nat → α → Prop) (f : α → Value) (vs : List α) :=
  Input m p (.load .ptr (get off)) (intE IntTy.u32 (get (off+8))) stride (rows m fuel rep f) (vs.map f)
end Series

namespace Animation
variable {v : Write.WAnimation}

structure Source (m : Mem) (p : Val) (fuel : Nat) (v : Write.WAnimation) : Prop where
  name : StringAt m p (get 0) v.name
  channels : Series.listAt m p fuel 16 176 Channel.Source Write.wChannel v.channels
  samplers : Series.listAt m p fuel 32 96 AnimSampler.Source Write.wAnimSampler v.samplers
  ext : ExtAt m p fuel (get 48) v.ext

theorem run (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+6 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_animation.body (Write.wAnimation v) := by
  let c : Ctx := {orig := m,p,b,depth,wd}
  let l := frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0]
  have vars : Vars c l := ⟨rfl,rfl,rfl,by simp [c],by simp [c],.inl rfl⟩
  have cap : c.depth+1 < 65536 := by simp [c]; omega
  have ch : key m 5814 "channels" := by apply keyOf lit <;> first | rfl | decide
  have sm : key m 1269 "samplers" := by apply keyOf lit <;> first | rfl | decide
  have cw : Series.Writer (Series.rows m fuel Channel.Source Write.wChannel) m 354 wd (depth+2) := by
    intro q val n _ _ _ _ rep rd stack tmp ev
    obtain ⟨x,rfl,field⟩ := rep
    exact Channel.call_channel (field rd) ((rd 4096 (by decide) (by simp [lit])).trans lit)
      stack (by omega) tmp ev
  have sw : Series.Writer (Series.rows m fuel AnimSampler.Source Write.wAnimSampler) m 355 wd (depth+2) := by
    intro q val n _ _ _ _ rep rd stack tmp ev
    obtain ⟨x,rfl,field⟩ := rep
    exact AnimSampler.call_anim_sampler (field rd) ((rd 4096 (by decide) (by simp [lit])).trans lit)
      stack (by omega) tmp ev
  have first := strStep (c := c) (fs := []) (by omega) (Keys.ofLiterals lit).name src.name (by decide) (by decide)
  refine start vars st cell (fun _ _ _ _ _ => rfl) (by simp [Temp,c]) first ?_
  refine thenStep (Series.seriesStep (vs := v.channels) (f := Write.wChannel)
    Series.channels_code cap ch src.channels cw (by recordKeys) (by recordSize)) ?_
  refine thenStep (Series.seriesStep (vs := v.samplers) (f := Write.wAnimSampler)
    Series.samplers_code cap sm src.samplers sw (by recordKeys) (by recordSize)) ?_
  exact extras (Nat.ne_of_lt cell.2.1) (by simp [c]; omega) (Keys.ofLiterals lit).ext src.ext
    (by recordSize) (by recordKeys) (by recordKeys) (by recordKeys)

theorem call_animation (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+6 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.i32 wd,.ptr b 0]) :
    Called m depth b l d 358 args (Write.wAnimation v) :=
  call (fn := Gen.tg3__serialize_animation) st cell ev rfl rfl (run src lit st room cell wd)

end Animation
end GlTF.C.Proofs.Convert.Record
