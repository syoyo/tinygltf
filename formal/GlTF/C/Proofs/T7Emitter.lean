import GlTF.C.Proofs.T7Projection
import GlTF.C.Proofs.T7OptionalChild

/-! Audio emitter and optional positional parameters (366). -/
namespace GlTF.C.Proofs.Convert.Record.Emitter
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

structure Source (m : Mem) (p : Val) (fuel : Nat) (v : Write.WAudioEmitter) : Prop where
  name : StringAt m p (get 0) v.name
  gain : realAt m p (get 16) v.gain
  loop : Load m p (load32 24) (.int IntTy.i32 (wrap32 v.loop))
  playing : Load m p (load32 28) (.int IntTy.i32 (wrap32 v.playing))
  type : StringAt m p (get 32) v.type
  distance : StringAt m p (get 48) v.distanceModel
  source : Load m p (load32 184) (.int IntTy.i32 (wrap32 v.source))
  positional : ∃ q, Load m p (get 64) q ∧ ∀ {n}, Reads m n → Positional.Source n q fuel v.positional
  ext : ExtAt m p fuel (get 192) v.ext

variable {m : Mem} {p : Val} {b depth fuel wd : Nat} {v : Write.WAudioEmitter}

theorem run (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+4 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_audio_emitter.body (Write.wAudioEmitter (wd != 0) v) := by
  let c := withSlot m p b depth wd
  have cap : c.depth < 65536 := by simp [c,withSlot]; omega
  have room' : c.depth+fuel+3 ≤ 65536 := by simp [c,withSlot]; omega
  have keys := Keys.ofLiterals lit
  have gain : key m 6098 "gain" := by apply keyOf lit <;> first | rfl | decide
  have loop : key m 6103 "loop" := by apply keyOf lit <;> first | rfl | decide
  have playing : key m 6108 "playing" := by apply keyOf lit <;> first | rfl | decide
  have distance : key m 6116 "distanceModel" := by apply keyOf lit <;> first | rfl | decide
  have pos : key m 6130 "positional" := by apply keyOf lit <;> first | rfl | decide
  obtain ⟨q,addr,rep⟩ := src.positional
  have child : Nested c 365 q (Positional.doc v.positional (wd != 0)) := by
    intro n _ _ _ _ rd stack tmp ev
    exact Positional.call_positional (rep rd)
      ((rd 4096 (by decide) (by simp [c,withSlot,lit])).trans lit) stack room' tmp ev
  refine startSlot st (by omega) cell (strStep (c := c) (fs := []) cap keys.name src.name
    (by decide) (by decide)) ?_
  refine thenStep (realDefault F64.one cap gain src.gain (by recordKeys) (by recordSize)) ?_
  refine thenStep (boolStep cap loop src.loop (by recordKeys) (by recordSize)) ?_
  refine thenStep (boolStep cap playing src.playing (by recordKeys) (by recordSize)) ?_
  refine thenStep (strStep cap keys.type src.type (by recordKeys) (by recordSize)) ?_
  refine thenStep (strStep cap distance src.distance (by recordKeys) (by recordSize)) ?_
  refine indexTail cap (sourceKey lit) src.source (by recordKeys) (by recordSize) ?_
  refine thenOptional (t := stackSlot depth) rfl pos (by recordKeys) (by recordSize) addr child ?_
  exact extras (Nat.ne_of_lt cell.2.1) room' keys.ext src.ext
    (by recordSize) (by recordKeys) (by recordKeys) (by recordKeys)

theorem call_emitter {args : List Expr} {l : Locals} {d : Nat}
    (src : Source m p fuel v) (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+4 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.i32 wd,.ptr b 0]) :
    Called m depth b l d 366 args (Write.wAudioEmitter (wd != 0) v) :=
  call (fn := Gen.tg3__serialize_audio_emitter) st cell ev rfl rfl (run src lit st room cell wd)

end GlTF.C.Proofs.Convert.Record.Emitter
