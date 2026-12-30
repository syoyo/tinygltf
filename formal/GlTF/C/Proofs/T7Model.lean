import GlTF.C.Proofs.T7ModelStrings
import GlTF.C.Proofs.T7Node

/-! Model header and metadata (367), including allocation failure and
    disposal. These lemmas isolate the record section loops. -/
namespace GlTF.C.Proofs.Convert.Record.Model
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

variable {m : Mem} {p : Val} {b depth fuel wd : Nat} {l : Locals} {args : List Expr} {d : Nat}
  {c : Ctx} {s r : Stmt} {w : Value} {es : Entries} {v : Write.WModel}

def context (m : Mem) (p : Val) (b depth wd images buffers : Nat) : Ctx :=
  {orig := m,p,b,depth := depth+3,wd,dst := 4,
   scratch := some ⟨stackSlot (depth+1),stackSlot (depth+2),images,buffers⟩}
def sectionGuard (d off : Nat) := Expr.land (.land (.var d) (Primitive.ptr off)) (Primitive.positive (off+8))

theorem skipSection {off : Nat} (src : emptyArray c.orig c.p off)
    (tail : Tail c es r w) :
    Tail c es (.seq (.ite (sectionGuard c.d off) s .skip) r) w := by
  intro l m ok vars flag state
  obtain ⟨_,_,_,ex,post⟩ := tail vars flag state
  have test : EvE Gen.prog ⟨l,m,false⟩ (sectionGuard c.d off) (boolVal false) := by
    cases ok with
    | false => exact .land_false (.land_false (.var flag) rfl) rfl
    | true =>
      have h : Obj c.orig m c.depth c.b es := state.1
      obtain ⟨q,n,ptr,num,guard⟩ := src
      rcases guard with rfl | ⟨a,o,rfl,rfl⟩
      · exact .land_false (.land_true (.var flag) rfl (ptr h.reads vars.input) rfl) rfl
      · exact .land_true (.land_true (.var flag) rfl (ptr h.reads vars.input) rfl) rfl
          (.bin (num h.reads vars.input) (.cast (.const _) rfl)
            (evalBin_gt_u32 0 0 (by decide) (by decide))) rfl
  exact ⟨_,_,_,ExS.seq (ExS.ite (bc := false) test rfl ExS.skip) ex,post⟩

def header (v : Write.WModel) : Fields :=
  [("asset",some (Write.wAsset v.asset)),("scene",Write.oIdx v.defaultScene),
    ("extensionsUsed",Write.oStrs v.extensionsUsed),("extensionsRequired",Write.oStrs v.extensionsRequired),
    ("thumbnails",Write.oInts v.thumbnails)]

structure Metadata (m : Mem) (p : Val) (fuel : Nat) (v : Write.WModel) : Prop where
  asset : ∃ a o, Load m p (get 328) (.ptr a o) ∧ ∀ {n}, Reads m n → Asset.Source n a o fuel v.asset
  scene : Load m p (load32 292) (.int IntTy.i32 (wrap32 v.defaultScene))
  used : ModelStrings m p (Primitive.ptr 296) (Primitive.count 304) v.extensionsUsed
  required : ModelStrings m p (Primitive.ptr 312) (Primitive.count 320) v.extensionsRequired
  thumbnails : Integers m p (Primitive.ptr 280) (Primitive.count 288) v.thumbnails
  ext : ∀ {n}, Reads m n → ExtAt n p fuel (get 464) v.ext

def beginModel (s : Stmt) : Stmt :=
  .seq (.seq (.ext (.stack 24) (some 6) []) (.seq (.ext (.stack 24) (some 7) [])
    (.ext (.stack 24) (some 8) [])))
    (.seq (.call none 264 [.var 4]) (.seq (.callS (some 5) 330 [get 328,.var 1,.var 6])
      (.seq (guarded 5 (.call (some 5) 293 [.var 4,keyE 6272,.var 6]))
        (.seq (whenOk 5 (.bin .ge (some IntTy.i32) (load32 292) zero) (intStmt 4 6363 (load32 292)))
          (.seq (guarded 5 (.callS (some 5) 323 [.var 4,keyE 6312,Primitive.ptr 296,Primitive.count 304]))
            (.seq (guarded 5 (.callS (some 5) 323 [.var 4,keyE 6327,Primitive.ptr 312,Primitive.count 320]))
              (.seq (guarded 5 (.callS (some 5) 321 [.var 4,keyE 6346,Primitive.ptr 280,Primitive.count 288])) s)))))))

def inputs (p : Val) (b wd images buffers : Nat) :=
  [p,.int IntTy.i32 wd,.int IntTy.i32 images,.int IntTy.i32 buffers,.ptr b 0]

theorem prefixRun (src : Metadata m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+6 ≤ 65536) (cell : Cell m b)
    (wd images buffers : Nat) (tail : Tail (context m p b depth wd images buffers) (emitted (header v)) s w) :
    Result m b (frameLocals [0,1,2,3,4] (inputs p b wd images buffers)) (beginModel s) w := by
  let c := context m p b depth wd images buffers
  let j := frameLocals [0,1,2,3,4] (inputs p b wd images buffers)
  let t := stackSlot depth
  let u := stackSlot (depth+1)
  let z := stackSlot (depth+2)
  let n := ((m.upd t zeroCell).upd u zeroCell).upd z zeroCell
  let lc := ((j.upd 6 (.ptr t 0)).upd 7 (.ptr u 0)).upd 8 (.ptr z 0)
  have vars : Vars c lc := by
    refine ⟨rfl,rfl,rfl,by simp [c,context],by simp [c,context],.inr (.inr ⟨rfl,?_⟩)⟩
    intro a ha
    cases Option.some.inj ha
    exact ⟨rfl,rfl,rfl,rfl⟩
  have cap : c.depth+1 < 65536 := by simp [c,context]; omega
  have first : depth < 65536 := by omega
  have second : depth+1 < 65536 := by omega
  have third : depth+2 < 65536 := by omega
  have st1 := st.push first zeroCell
  have st2 := st1.push second zeroCell
  have st3 : StackPrefix n c.depth := st2.push third zeroCell
  have push := ExS.seq (st.exec (p := Gen.prog) (lc := j) (d := 6) (n := 24) first (by decide))
    (ExS.seq (st1.exec (d := 7) (n := 24) second (by decide)) (st2.exec (d := 8) (n := 24) third (by decide)))
  have keep (x : Nat) (live : (m x).isSome) : n x = m x := by
    have ne (i : Nat) (le : depth ≤ i) (hi : i < 65536) : x ≠ stackSlot i := by
      intro eq; simp [eq,st.free i le hi] at live
    simp [n,t,u,z,ne _ (Nat.le_refl _) first,ne _ (by omega) second,ne _ (by omega) third]
  obtain ⟨hi,bm,buf,hb,space⟩ := cell
  have live : (m b).isSome := by simp [hb]
  have cell' : Cell n b := ⟨hi,bm,buf,(keep b live).trans hb,space⟩
  obtain ⟨blk,init,val⟩ := container .obj (lc := lc) (i := 4) cell' rfl
  let mid := n.upd b blk
  have obj : Obj m mid c.depth b [] :=
    ⟨stack_upd st3 (by rw [keep b live]; exact live),hi,⟨[],val,by simp⟩,
      fun x l xb _ _ => (Mem.upd_ne _ _ xb).trans (keep x l)⟩
  have empty : m t = none := st.free _ (Nat.le_refl _) first
  have bt : b ≠ t := by intro e; simp [e,empty] at live
  have tc : Cell mid t := ⟨(stackSlot_bounds first).1,(stackSlot_bounds first).2.2,zeroCell,
    by rw [show mid t = n t from Mem.upd_ne _ _ (Ne.symm bt)]; simp [n,t,u,z,stackSlot,Mem.upd],by simp [zeroCell]⟩
  obtain ⟨a,o,addr,field⟩ := src.asset
  obtain ⟨ok,out,build,⟨frame,ids,tree⟩,stack⟩ := Asset.call (d := 5) (lc := lc)
    (args := [get 328,.var 1,.var 6]) (field obj.reads)
    ((obj.reads 4096 (by decide) (by simp [lit])).trans lit) obj.stack (by simp [c,context]; omega)
    tc (.cons (addr obj.reads vars.input) (.cons (.var vars.wd) (.cons (.var rfl) .nil)))
  have ka : key m 6272 "asset" := by apply keyOf lit <;> first | rfl | decide
  have ks : key m 6363 "scene" := by apply keyOf lit <;> first | rfl | decide
  have ku : key m 6312 "extensionsUsed" := by apply keyOf lit <;> first | rfl | decide
  have kr : key m 6327 "extensionsRequired" := by apply keyOf lit <;> first | rfl | decide
  have kt : key m 6346 "thumbnails" := by apply keyOf lit <;> first | rfl | decide
  have act : Action c out (lc.upd 5 (status ok)) (guarded 5 (.call (some 5) 293 [.var 4,keyE 6272,.var 6]))
      (emitted [("asset",some (Write.wAsset v.asset))]) := by
    cases ok with
    | false =>
      obtain ⟨_,par⟩ := obj.tree
      refine ⟨false,out,?_,⟨(par.keep tc.1 bt frame).dispose,?_⟩,by simp⟩
      · change ExS _ _ _ _ ⟨(lc.upd 5 (status false)).upd 5 (status false),out,false⟩
        rw [Locals.upd_upd]
        exact ExS.ite (bc := false) (.var (v := status false) (by simp)) rfl ExS.skip
      · intro x old xb _ xm
        change (m x).isSome at old
        exact (frame x (by rw [obj.frame x old xb xb xm]; exact old)
          (fun e => by simp [e,empty] at old) (fun e => by simp [e,empty] at old) xm).trans
            (obj.frame x old xb xb xm)
    | true =>
      obtain ⟨q,final,take,res,above⟩ := obj.take (lc := lc.upd 5 (status true)) (d := 5)
        (args := [.var 4,keyE 6272,.var 6]) tc bt empty ka (by decide) stack frame tree
        (.cons (.var rfl) (.cons (.const _) (.cons (.var rfl) .nil)))
      refine ⟨q,_,ExS.ite (bc := true) (.var (v := status true) (by simp)) rfl take,res,?_⟩
      intro ok i eq
      have slots : i = u ∨ i = z := by simpa [c,context,u,z] using eq
      have info : m i = none ∧ stackBlockBase ≤ i ∧ i < allocMetaBlockId ∧ i ≠ t ∧ n i = some zeroCell := by
        rcases slots with rfl | rfl
        · exact ⟨st.free _ (by omega : depth ≤ depth+1) second,(stackSlot_bounds second).1,
            (stackSlot_bounds second).2.2,by simp [u,t,stackSlot],by simp [n,u,z,stackSlot,Mem.upd]⟩
        · exact ⟨st.free _ (by omega : depth ≤ depth+2) third,(stackSlot_bounds third).1,
            (stackSlot_bounds third).2.2,by simp [z,t,stackSlot],by simp [n,z]⟩
      obtain ⟨fresh,high,bound,it,cell⟩ := info
      have ib : i ≠ b := by intro e; rw [e,hb] at fresh; contradiction
      have midCell : mid i = some zeroCell := (Mem.upd_ne _ _ ib).trans cell
      exact ⟨fresh,Ne.symm ib,high,bound,zeroCell,
        (above ok i (by simp [midCell]) high ib it (Nat.ne_of_lt bound)).trans midCell,by simp [zeroCell]⟩
  have more : End c out (lc.upd 5 (status ok)) (match beginModel s with
      | .seq _ (.seq _ (.seq _ rest)) => rest | _ => .skip) w := by
    refine cont (vars.next ok) act ?_
    refine indexTail (by omega) ks src.scene (by recordKeys) (by recordSize) ?_
    refine thenStep (modelStringsStep cap ku src.used (by recordKeys) (by recordSize)) ?_
    refine thenStep (modelStringsStep cap kr src.required (by recordKeys) (by recordSize)) ?_
    exact thenStep (intsStep cap kt src.thumbnails (by recordKeys) (by recordSize)) tail
  obtain ⟨_,_,_,ex,post⟩ := more
  exact ⟨_,_,_,ExS.seq push (ExS.seq init (ExS.seq build ex)),post⟩


/-- A model carrying metadata, raw extensions and thumbnails alone. -/
structure MetadataOnly (m : Mem) (p : Val) (fuel : Nat) (v : Write.WModel)
    : Prop extends Metadata m p fuel v where
  buffers : v.buffers = [] ∧ emptyArray m p 40
  bufferViews : v.bufferViews = [] ∧ emptyArray m p 56
  accessors : v.accessors = [] ∧ emptyArray m p 8
  meshes : v.meshes = [] ∧ emptyArray m p 88
  nodes : v.nodes = [] ∧ emptyArray m p 104
  materials : v.materials = [] ∧ emptyArray m p 72
  textures : v.textures = [] ∧ emptyArray m p 120
  samplers : v.samplers = [] ∧ emptyArray m p 168
  images : v.images = [] ∧ emptyArray m p 136
  skins : v.skins = [] ∧ emptyArray m p 152
  animations : v.animations = [] ∧ emptyArray m p 24
  cameras : v.cameras = [] ∧ emptyArray m p 184
  scenes : v.scenes = [] ∧ emptyArray m p 200
  files : v.files = [] ∧ emptyArray m p 264
  lights : v.lights = [] ∧ emptyArray m p 216
  audioSources : v.audioSources = [] ∧ emptyArray m p 248
  audioEmitters : v.audioEmitters = [] ∧ emptyArray m p 232

theorem metadata_doc (src : MetadataOnly m p fuel v) (wd emb : Bool) :
    Write.toJson wd emb v = Write.mk (header v ++ Write.extMembers v.ext) := by
  have same : Write.docExts wd v = id := by
    funext es
    simp [Write.docExts,src.lights.1,src.audioSources.1,src.audioEmitters.1,Write.oList,Write.addExt]
  rw [Write.toJson,same,src.buffers.1,src.bufferViews.1,src.accessors.1,src.meshes.1,src.nodes.1,src.materials.1,src.textures.1,src.samplers.1,src.images.1,src.skins.1,src.animations.1,src.cameras.1,src.scenes.1,src.files.1]
  rfl

def dropSeq : Nat → Stmt → Stmt
  | 0, x => x
  | n+1, .seq _ r => dropSeq n r
  | _, _ => .skip

def sections := dropSeq 8 Gen.tg3__serialize_model.body
theorem translated : Gen.tg3__serialize_model.body = beginModel sections := rfl

theorem metadata_run (src : MetadataOnly m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+6 ≤ 65536) (cell : Cell m b)
    (wd images buffers : Nat) :
    Result m b (frameLocals [0,1,2,3,4] (inputs p b wd images buffers))
      Gen.tg3__serialize_model.body (Write.toJson (wd != 0) (buffers != 0) v) := by
  rw [translated,metadata_doc src]
  refine prefixRun src.toMetadata lit st room cell wd images buffers ?_
  refine skipSection src.buffers.2 ?_
  refine skipSection src.bufferViews.2 ?_
  refine skipSection src.accessors.2 ?_
  refine skipSection src.meshes.2 ?_
  refine skipSection src.nodes.2 ?_
  refine skipSection src.materials.2 ?_
  refine skipSection src.textures.2 ?_
  refine skipSection src.samplers.2 ?_
  refine skipSection src.images.2 ?_
  refine skipSection src.skins.2 ?_
  refine skipSection src.animations.2 ?_
  refine skipSection src.cameras.2 ?_
  refine skipSection src.scenes.2 ?_
  refine skipSection src.files.2 ?_
  refine afterExtras (by simp [context]; omega) (Keys.ofLiterals lit).ext (src.ext (fun _ _ _ => rfl))
    (by simp [header]) (by unfold header; recordKeys) (by unfold header; recordKeys)
    (by unfold header; recordKeys) ?_
  refine skipSection src.lights.2 ?_
  refine skipSection src.audioSources.2 ?_
  refine skipSection src.audioEmitters.2 ?_
  exact finish_ok (Nat.ne_of_lt cell.2.1)

theorem call_metadata {images buffers : Nat} (src : MetadataOnly m p fuel v)
    (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+6 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args (inputs p b wd images buffers)) :
    Called m depth b l d 367 args (Write.toJson (wd != 0) (buffers != 0) v) :=
  call (fn := Gen.tg3__serialize_model) st cell ev rfl rfl
    (metadata_run src lit st room cell wd images buffers)

end GlTF.C.Proofs.Convert.Record.Model
