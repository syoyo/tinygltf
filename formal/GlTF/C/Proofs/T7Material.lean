import GlTF.C.Proofs.T7Overlay
import GlTF.C.Proofs.T7Pbr
import GlTF.C.Proofs.T7OptionalChild

/-! Material properties including alpha mode and PBR object omission.
    Nonempty LOD lists update MSFT_lod after raw extensions are written. -/
namespace GlTF.C.Proofs.Convert.Record.Material
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 7000000
set_option maxRecDepth 30000

variable {m : Mem} {p : Val} {b depth fuel wd : Nat} {l : Locals} {args : List Expr} {d : Nat}
  {c : Ctx} {r : Stmt} {w : Value} {fs : Fields}
  {ko : Nat} {e : Expr} {s : Bytes} {v : Write.WMaterial}

def notTypeE (d : Nat) (e : Expr) (ko : Nat) :=
  Expr.land (.land (.var d) (.load .ptr (.field e 0))) (.un .lnot IntTy.i32 (.call 26 [e,keyE ko]))

theorem alphaTest {n : Mem} {cs : Bytes} (h : Discriminator n p e s)
    (lit : n 4096 = some Gen.literals) (rd : Reads n m) (hp : l 0 = some p)
    (flag : l d = some (status true))
    (data : (Gen.literals.drop ko).take cs.length = cs)
    (nul : Gen.literals[ko+cs.length]? = some 0)
    (nz : 0 ∉ cs) (small : cs.length < 4294967296) :
    ∃ on, EvE Gen.prog ⟨l,m,false⟩ (notTypeE d e ko) (boolVal on) ∧
      (if on then Write.oStr s else none) = (if s = cs then none else Write.oStr s) := by
  obtain ⟨a,o,cell,ptr,sb,so,src,addr,rep,lo,sl,off,bs⟩ := h
  have block := (rd a lo (by simp [rep.block])).trans rep.block
  have cur := (rd sb sl (by simp [rep.source.block])).trans rep.source.block
  have lits := (rd 4096 (by decide) (by simp [lit])).trans lit
  have base := evFieldShift (off := 0) (addr rd hp) block (by have := rep.data.1; omega)
  rcases rep.source.address with eq | ⟨eq,_,_,hl⟩
  · subst ptr
    obtain ⟨hb,ho,len⟩ := rep.bounds (by simp)
    have cmp := evStrEqCstr l m false a o 4096 ko ⟨sb,so⟩ cell Gen.literals src s cs e
      (addr rd hp) block lits (by have := len.1; omega) len.2.1 len.2.2
      (fun _ => rep.data.2.1) ⟨by show sb < _; omega,off⟩ cur rep.source.space bs data nul
      (fun i _ eq => nz (List.mem_of_getElem? eq)) small
    have hv : Val.int IntTy.i32 (if s = cs then 1 else 0) = boolVal (decide (s = cs)) := by
      by_cases h : s = cs <;> simp [h,boolVal]
    rw [hv] at cmp
    have neg : EvE Gen.prog ⟨l,m,false⟩ (.un .lnot IntTy.i32 (.call 26 [e,keyE ko]))
        (boolVal (!decide (s = cs))) := EvE.un cmp (by cases decide (s = cs) <;> rfl)
    refine ⟨_,EvE.land_true (EvE.land_true (.var flag) rfl
      (evLoadPtrK base block rep.data hb ho) rfl) rfl neg (truthy_boolVal _),?_⟩
    by_cases eq : s = cs <;> simp [eq]
  · subst ptr
    refine ⟨false,EvE.land_false (EvE.land_true (.var flag) rfl (evLoadNullAt base block rep.data) rfl) rfl,?_⟩
    simp [List.eq_nil_of_length_eq_zero hl,Write.oStr]

theorem alphaTail (src : Discriminator c.orig c.p (get 40) s)
    (lit : c.orig 4096 = some Gen.literals) (room : c.depth < 65536)
    (ne : str "alphaMode" ∉ names fs) (len : fs.length ≤ 16)
    (tail : Tail c (emitted (add fs "alphaMode" (if s = str "OPAQUE" then none else Write.oStr s))) r w) :
    Tail c (emitted fs) (.seq (.ite (notTypeE c.d (get 40) 6) (strStmt c.dst 4991 (get 40)) .skip) r) w := by
  intro l m ok vars flag state
  refine cont vars ?_ tail
  cases ok with
  | false =>
    refine ⟨false,m,?_,state.1,by simp⟩
    rw [skipFlag flag]
    exact ExS.ite (bc := false) (.land_false (.land_false (.var flag) rfl) rfl) rfl ExS.skip
  | true =>
    have h : Obj c.orig m c.depth c.b (emitted fs) := state.1
    obtain ⟨on,test,eq⟩ := alphaTest (ko := 6) (cs := str "OPAQUE") src lit h.reads
      vars.input flag rfl rfl (by decide) (by decide)
    rw [← eq]
    cases on with
    | false =>
      refine ⟨true,m,?_,?_⟩
      · rw [skipFlag flag]
        exact ExS.ite (bc := false) test rfl ExS.skip
      · simpa [add,emitted] using state
    | true =>
      have ky : key c.orig 4991 "alphaMode" := by apply keyOf lit <;> first | rfl | decide
      obtain ⟨z,out,run,post⟩ := strStep room ky src.field ne len vars h (state.2 rfl)
      exact ⟨z,out,ExS.ite (bc := true) test rfl run,post⟩

structure Source (m : Mem) (p : Val) (fuel : Nat) (v : Write.WMaterial) : Prop where
  name : StringAt m p (get 0) v.name
  pbr : ∃ q, Load m p (get 88) q ∧ ∀ {n}, Reads m n → Pbr.Source n q fuel v.pbr
  normal : TextureAt m p fuel (get 368) .normal v.normalTexture
  occlusion : TextureAt m p fuel (get 456) .occlusion v.occlusionTexture
  emissive : TextureAt m p fuel (get 544) .plain (plainTex v.emissiveTexture)
  factor : Triple m p (get 16) v.emissiveFactor
  mode : Discriminator m p (get 40) v.alphaMode
  cutoff : realAt m p (get 56) v.alphaCutoff
  doubleSided : Load m p (load32 64) (.int IntTy.i32 (wrap32 v.doubleSided))
  ext : ExtAt m p fuel (get 624) v.ext
  lods : Integers m p (.load .ptr (get 72)) (intE IntTy.u32 (get 80)) v.lods
  space : OverlayRoom (Write.rawExts v.ext) "MSFT_lod"

theorem run (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+5 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_material.body (Write.wMaterial (wd != 0) v) := by
  let c := withSlot m p b depth wd
  have cap : c.depth < 65536 := by simp [c,withSlot]; omega
  have room' : c.depth+fuel+4 ≤ 65536 := by simp [c,withSlot]; omega
  have keys := Keys.ofLiterals lit
  have pbr : key m 5025 "pbrMetallicRoughness" := by apply keyOf lit <;> first | rfl | decide
  have norm : key m 5166 "normalTexture" := by apply keyOf lit <;> first | rfl | decide
  have occ : key m 5180 "occlusionTexture" := by apply keyOf lit <;> first | rfl | decide
  have em : key m 5197 "emissiveTexture" := by apply keyOf lit <;> first | rfl | decide
  have factor : key m 4976 "emissiveFactor" := by apply keyOf lit <;> first | rfl | decide
  have cutoff : key m 5001 "alphaCutoff" := by apply keyOf lit <;> first | rfl | decide
  have sided : key m 5013 "doubleSided" := by apply keyOf lit <;> first | rfl | decide
  obtain ⟨q,addr,rep⟩ := src.pbr
  have child : Nested c 345 q (Write.wPbr (wd != 0) v.pbr) := by
    intro n _ _ _ _ rd stack tmp ev
    exact Pbr.call_pbr (rep rd) ((rd 4096 (by decide) (by simp [c,withSlot,lit])).trans lit)
      stack room' tmp ev
  rw [Write.wMaterial]
  refine startSlot st (by omega) cell (strStep (c := c) (fs := []) cap keys.name src.name
    (by decide) (by decide)) ?_
  refine thenOptional (t := stackSlot depth) rfl pbr (by recordKeys) (by recordSize) addr child ?_
  refine thenStep (textureStep room' lit norm src.normal (by recordKeys) (by recordSize)) ?_
  refine thenStep (textureStep room' lit occ src.occlusion (by recordKeys) (by recordSize)) ?_
  refine thenStep (textureStep room' lit em src.emissive (by recordKeys) (by recordSize)) ?_
  refine tripleTail F64.zero (by simp [withSlot]; omega) factor src.factor (by recordKeys) (by recordSize) ?_
  refine alphaTail src.mode lit cap (by recordKeys) (by recordSize) ?_
  refine thenStep (realDefault F64.half cap cutoff src.cutoff (by recordKeys) (by recordSize)) ?_
  refine thenStep (boolStep cap sided src.doubleSided (by recordKeys) (by recordSize)) ?_
  refine afterExtras (by simp [withSlot]; omega) keys.ext src.ext (by recordSize)
    (by recordKeys) (by recordKeys) (by recordKeys) ?_
  have n5213 : key m 5213 "MSFT_lod" := by apply keyOf lit <;> first | rfl | decide
  have k5222 : key m 5222 "ids" := by apply keyOf lit <;> first | rfl | decide
  refine thenStep (typedArray (e := v.ext) (off := 72) (by change c.depth+1 < 65536; omega) lit
    n5213 k5222 src.lods src.space (by recordKeys) (by recordSize)) ?_
  exact finish_ok (Nat.ne_of_lt cell.2.1)

theorem call_material (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+5 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.i32 wd,.ptr b 0]) :
    Called m depth b l d 346 args (Write.wMaterial (wd != 0) v) :=
  call (fn := Gen.tg3__serialize_material) st cell ev rfl rfl (run src lit st room cell wd)

end GlTF.C.Proofs.Convert.Record.Material
