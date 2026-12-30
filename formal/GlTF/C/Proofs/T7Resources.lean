import GlTF.C.Proofs.T7WriterKeys

/-! Resource record writers (340–344). Extensions can precede optional
    index fields, so the remainder of the writer still owns the parent. -/
namespace GlTF.C.Proofs.Convert.Record
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

variable {m : Mem} {b depth wd fuel : Nat} {p : Val}
  {c : Ctx} {fs : Fields} {k : String} {ko : Nat} {e : Expr} {r : Stmt} {w : Value}

theorem indexTail {i : Int32} (room : c.depth < 65536) (ky : key c.orig ko k)
    (src : Load c.orig c.p e (.int IntTy.i32 (wrap32 i)))
    (ne : str k ∉ names fs) (len : fs.length ≤ 16)
    (tail : Tail c (emitted (add fs k (Write.oIdx i))) r w) :
    Tail c (emitted fs) (.seq (whenOk c.d (.bin .ge (some IntTy.i32) e zero)
      (intStmt c.dst ko e)) r) w := by
  have test : Load c.orig c.p (.bin .ge (some IntTy.i32) e zero) (boolVal (decide (i.toInt ≥ 0))) := by
    intro n l rd hp
    have cmp := evalBin_ge_i32_toInt _ 0 (w32 i) (by decide)
    rw [toInt_i32_wrap32',toInt_i32_zero] at cmp
    exact EvE.bin (src rd hp) (EvE.const _) cmp
  refine conditional test (truthy_boolVal _) (fun _ => i32Step room ky src ne len) ?_
  by_cases hi : i.toInt < 0
  · simpa [Write.oIdx,hi,show ¬i.toInt ≥ 0 by omega] using tail
  · simpa [Write.oIdx,hi,show i.toInt ≥ 0 by omega] using tail

theorem intDefault {i : Int32} (d : Int32) (room : c.depth < 65536)
    (ky : key c.orig ko k) (src : Load c.orig c.p e (.int IntTy.i32 (wrap32 i)))
    (ne : str k ∉ names fs) (len : fs.length ≤ 16) :
    Step c (emitted fs) (defaultStmt c.dst ko 312 e (.const (.int IntTy.i32 (wrap32 d))))
      (emitted (add fs k (Write.dInt i d (c.wd != 0)))) := by
  have g := defaultStep (defE := .const (.int IntTy.i32 (wrap32 d))) room ky src
    (fun {_ _} => EvE.const _) (.int (wrap32 i) (wrap32 d) (w32 i) (w32 d)) ne len
  simpa [toInt_i32_wrap32',Int32.toInt_inj,Write.dInt,Write.i32] using g

theorem mimeTypeKey (lit : m 4096 = some Gen.literals) : key m 4892 "mimeType" := by
  apply keyOf lit <;> first | rfl | decide

theorem wrapSKey (lit : m 4096 = some Gen.literals) : key m 4930 "wrapS" := by
  apply keyOf lit <;> first | rfl | decide

theorem wrapTKey (lit : m 4096 = some Gen.literals) : key m 4936 "wrapT" := by
  apply keyOf lit <;> first | rfl | decide

theorem minFilterKey (lit : m 4096 = some Gen.literals) : key m 4910 "minFilter" := by
  apply keyOf lit <;> first | rfl | decide

theorem magFilterKey (lit : m 4096 = some Gen.literals) : key m 4920 "magFilter" := by
  apply keyOf lit <;> first | rfl | decide

theorem samplerKey (lit : m 4096 = some Gen.literals) : key m 4951 "sampler" := by
  apply keyOf lit <;> first | rfl | decide

theorem sourceKey (lit : m 4096 = some Gen.literals) : key m 4959 "source" := by
  apply keyOf lit <;> first | rfl | decide

macro "resourceKeys" : tactic =>
  `(tactic| (simp only [names,add,Write.extMembers,List.map_append,List.map_nil,List.map_cons,
    List.nil_append,List.append_nil,List.cons_append] <;> decide))

macro "resourceSize" : tactic => `(tactic| simp [add,Write.extMembers])

namespace Image
structure Source (m : Mem) (p : Val) (fuel : Nat) (v : Write.WImage) : Prop where
  name : StringAt m p (get 0) v.name
  uri : StringAt m p (get 80) v.uri
  mimeType : StringAt m p (get 64) v.mimeType
  ext : ExtAt m p fuel (get 104) v.ext
  bufferView : Load m p (load32 56) (.int IntTy.i32 (wrap32 v.bufferView))

variable {v : Write.WImage} {embed : Nat}

theorem run (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+3 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2,3] [p,.int IntTy.i32 wd,.int IntTy.i32 embed,.ptr b 0])
      Gen.tg3__serialize_image.body (Write.wImage v) := by
  let c : Ctx := {orig := m,p,b,depth,wd,embed,dst := 3}
  let l := frameLocals [0,1,2,3] [p,.int IntTy.i32 wd,.int IntTy.i32 embed,.ptr b 0]
  have vars : Vars c l := ⟨rfl,rfl,rfl,fun _ => rfl,by simp [c],.inr (.inl rfl)⟩
  have keys := Keys.ofLiterals lit
  have cap : c.depth < 65536 := by simp [c]; omega
  have first := strStep (fs := []) cap keys.name src.name (by decide) (by decide)
  refine start vars st cell (fun _ _ _ _ _ => rfl) (by simp [Temp,c]) first ?_
  refine thenStep (strStep cap keys.uri src.uri (by resourceKeys) (by resourceSize)) ?_
  refine thenStep (strStep cap (mimeTypeKey lit) src.mimeType (by resourceKeys) (by resourceSize)) ?_
  refine afterExtras room keys.ext src.ext (by resourceSize) (by resourceKeys)
    (by resourceKeys) (by resourceKeys) ?_
  refine indexTail (by exact cap) keys.view src.bufferView (by resourceKeys) (by resourceSize) ?_
  exact finish_ok (Nat.ne_of_lt cell.2.1)

theorem call_image {l : Locals} {args : List Expr} {d : Nat}
    (src : Source m p fuel v) (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+3 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.i32 wd,.int IntTy.i32 embed,.ptr b 0]) :
    Called m depth b l d 340 args (Write.wImage v) :=
  call (fn := Gen.tg3__serialize_image) st cell ev rfl rfl (run src lit st room cell wd)

theorem callFunc_image (wd : Nat) (src : Source m p fuel v)
    (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+3 ≤ 65536) (cell : Cell m b) :
    ∃ out ok K, (∀ n, K ≤ n → callFunc Gen.prog n 340 [p,.int IntTy.i32 wd,.int IntTy.i32 embed,.ptr b 0]
      m = .ok (some (status ok),out)) ∧ Post m out b (Write.wImage v) ok := by
  obtain ⟨_,out,ok,ex,post⟩ := run (embed := embed) src lit st room cell wd
  obtain ⟨K,result⟩ := callFunc_of_ExS (fn := Gen.tg3__serialize_image) (f := 340)
    (args := [p,.int IntTy.i32 wd,.int IntTy.i32 embed,.ptr b 0]) rfl rfl ex
  exact ⟨out,ok,K,result,post⟩
end Image

namespace Sampler
structure Source (m : Mem) (p : Val) (fuel : Nat) (v : Write.WSampler) : Prop where
  name : StringAt m p (get 0) v.name
  wrapS : Load m p (load32 24) (.int IntTy.i32 (wrap32 v.core.wrapS))
  wrapT : Load m p (load32 28) (.int IntTy.i32 (wrap32 v.core.wrapT))
  ext : ExtAt m p fuel (get 32) v.ext
  minFilter : Load m p (load32 16) (.int IntTy.i32 (wrap32 v.core.minFilter))
  magFilter : Load m p (load32 20) (.int IntTy.i32 (wrap32 v.core.magFilter))

variable {v : Write.WSampler}

theorem run (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+3 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_sampler.body (Write.wSampler (wd != 0) v) := by
  let c : Ctx := {orig := m,p,b,depth,wd}
  let l := frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0]
  have vars : Vars c l := ⟨rfl,rfl,rfl,by simp [c],by simp [c],.inl rfl⟩
  have keys := Keys.ofLiterals lit
  have cap : c.depth < 65536 := by simp [c]; omega
  have first := strStep (fs := []) cap keys.name src.name (by decide) (by decide)
  refine start vars st cell (fun _ _ _ _ _ => rfl) (by simp [Temp,c]) first ?_
  refine thenStep (intDefault 10497 cap (wrapSKey lit) src.wrapS (by resourceKeys) (by resourceSize)) ?_
  refine thenStep (intDefault 10497 cap (wrapTKey lit) src.wrapT (by resourceKeys) (by resourceSize)) ?_
  refine afterExtras room keys.ext src.ext (by resourceSize) (by resourceKeys)
    (by resourceKeys) (by resourceKeys) ?_
  refine indexTail (by exact cap) (minFilterKey lit) src.minFilter (by resourceKeys) (by resourceSize) ?_
  refine indexTail (by exact cap) (magFilterKey lit) src.magFilter (by resourceKeys) (by resourceSize) ?_
  exact finish_ok (Nat.ne_of_lt cell.2.1)

theorem call_sampler {l : Locals} {args : List Expr} {d : Nat}
    (src : Source m p fuel v) (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+3 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.i32 wd,.ptr b 0]) :
    Called m depth b l d 341 args (Write.wSampler (wd != 0) v) :=
  call (fn := Gen.tg3__serialize_sampler) st cell ev rfl rfl (run src lit st room cell wd)

theorem callFunc_sampler (wd : Nat) (src : Source m p fuel v)
    (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+3 ≤ 65536) (cell : Cell m b) :
    ∃ out ok K, (∀ n, K ≤ n → callFunc Gen.prog n 341 [p,.int IntTy.i32 wd,.ptr b 0]
      m = .ok (some (status ok),out)) ∧ Post m out b (Write.wSampler (wd != 0) v) ok := by
  obtain ⟨_,out,ok,ex,post⟩ := run src lit st room cell wd
  obtain ⟨K,result⟩ := callFunc_of_ExS (fn := Gen.tg3__serialize_sampler) (f := 341)
    (args := [p,.int IntTy.i32 wd,.ptr b 0]) rfl rfl ex
  exact ⟨out,ok,K,result,post⟩
end Sampler

namespace TextureRecord
structure Source (m : Mem) (p : Val) (fuel : Nat) (v : Write.WTexture) : Prop where
  name : StringAt m p (get 0) v.name
  ext : ExtAt m p fuel (get 24) v.ext
  sampler : Load m p (load32 16) (.int IntTy.i32 (wrap32 v.core.sampler))
  source : Load m p (load32 20) (.int IntTy.i32 (wrap32 v.core.source))

variable {v : Write.WTexture}

theorem run (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+3 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_texture.body (Write.wTexture v) := by
  let c : Ctx := {orig := m,p,b,depth,wd}
  let l := frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0]
  have vars : Vars c l := ⟨rfl,rfl,rfl,by simp [c],by simp [c],.inl rfl⟩
  have keys := Keys.ofLiterals lit
  have cap : c.depth < 65536 := by simp [c]; omega
  have first := strStep (fs := []) cap keys.name src.name (by decide) (by decide)
  refine start vars st cell (fun _ _ _ _ _ => rfl) (by simp [Temp,c]) first ?_
  refine afterExtras room keys.ext src.ext (by resourceSize) (by resourceKeys)
    (by resourceKeys) (by resourceKeys) ?_
  refine indexTail (by exact cap) (samplerKey lit) src.sampler (by resourceKeys) (by resourceSize) ?_
  refine indexTail (by exact cap) (sourceKey lit) src.source (by resourceKeys) (by resourceSize) ?_
  exact finish_ok (Nat.ne_of_lt cell.2.1)

theorem call_texture {l : Locals} {args : List Expr} {d : Nat}
    (src : Source m p fuel v) (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+3 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.i32 wd,.ptr b 0]) :
    Called m depth b l d 342 args (Write.wTexture v) :=
  call (fn := Gen.tg3__serialize_texture) st cell ev rfl rfl (run src lit st room cell wd)

theorem callFunc_texture (wd : Nat) (src : Source m p fuel v)
    (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+3 ≤ 65536) (cell : Cell m b) :
    ∃ out ok K, (∀ n, K ≤ n → callFunc Gen.prog n 342 [p,.int IntTy.i32 wd,.ptr b 0]
      m = .ok (some (status ok),out)) ∧ Post m out b (Write.wTexture v) ok := by
  obtain ⟨_,out,ok,ex,post⟩ := run src lit st room cell wd
  obtain ⟨K,result⟩ := callFunc_of_ExS (fn := Gen.tg3__serialize_texture) (f := 342)
    (args := [p,.int IntTy.i32 wd,.ptr b 0]) rfl rfl ex
  exact ⟨out,ok,K,result,post⟩
end TextureRecord

namespace AudioSource
structure Source (m : Mem) (p : Val) (fuel : Nat) (v : Write.WAudioSource) : Prop where
  name : StringAt m p (get 0) v.name
  uri : StringAt m p (get 16) v.uri
  bufferView : Load m p (load32 32) (.int IntTy.i32 (wrap32 v.bufferView))
  mimeType : StringAt m p (get 40) v.mimeType
  ext : ExtAt m p fuel (get 56) v.ext

variable {v : Write.WAudioSource}

theorem run (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+3 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_audio_source.body (Write.wAudioSource v) := by
  let c : Ctx := {orig := m,p,b,depth,wd}
  let l := frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0]
  have vars : Vars c l := ⟨rfl,rfl,rfl,by simp [c],by simp [c],.inl rfl⟩
  have keys := Keys.ofLiterals lit
  have cap : c.depth < 65536 := by simp [c]; omega
  have first := strStep (fs := []) cap keys.name src.name (by decide) (by decide)
  refine start vars st cell (fun _ _ _ _ _ => rfl) (by simp [Temp,c]) first ?_
  refine thenStep (strStep cap keys.uri src.uri (by resourceKeys) (by resourceSize)) ?_
  refine indexTail (by exact cap) keys.view src.bufferView (by resourceKeys) (by resourceSize) ?_
  refine thenStep (strStep cap (mimeTypeKey lit) src.mimeType (by resourceKeys) (by resourceSize)) ?_
  refine afterExtras room keys.ext src.ext (by resourceSize) (by resourceKeys)
    (by resourceKeys) (by resourceKeys) ?_
  exact finish_ok (Nat.ne_of_lt cell.2.1)

theorem call_audio_source {l : Locals} {args : List Expr} {d : Nat}
    (src : Source m p fuel v) (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+3 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.i32 wd,.ptr b 0]) :
    Called m depth b l d 343 args (Write.wAudioSource v) :=
  call (fn := Gen.tg3__serialize_audio_source) st cell ev rfl rfl (run src lit st room cell wd)

theorem callFunc_audio_source (wd : Nat) (src : Source m p fuel v)
    (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+3 ≤ 65536) (cell : Cell m b) :
    ∃ out ok K, (∀ n, K ≤ n → callFunc Gen.prog n 343 [p,.int IntTy.i32 wd,.ptr b 0]
      m = .ok (some (status ok),out)) ∧ Post m out b (Write.wAudioSource v) ok := by
  obtain ⟨_,out,ok,ex,post⟩ := run src lit st room cell wd
  obtain ⟨K,result⟩ := callFunc_of_ExS (fn := Gen.tg3__serialize_audio_source) (f := 343)
    (args := [p,.int IntTy.i32 wd,.ptr b 0]) rfl rfl ex
  exact ⟨out,ok,K,result,post⟩
end AudioSource

namespace FileRecord
structure Source (m : Mem) (p : Val) (fuel : Nat) (v : Write.WFile) : Prop where
  uri : StringAt m p (get 0) v.uri
  mimeType : StringAt m p (get 16) v.mimeType
  ext : ExtAt m p fuel (get 32) v.ext

variable {v : Write.WFile}

theorem run (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+3 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_file.body (Write.wFile v) := by
  let c : Ctx := {orig := m,p,b,depth,wd}
  let l := frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0]
  have vars : Vars c l := ⟨rfl,rfl,rfl,by simp [c],by simp [c],.inl rfl⟩
  have keys := Keys.ofLiterals lit
  have cap : c.depth < 65536 := by simp [c]; omega
  have first := strStep (fs := []) cap keys.uri src.uri (by decide) (by decide)
  refine start vars st cell (fun _ _ _ _ _ => rfl) (by simp [Temp,c]) first ?_
  refine thenStep (strStep cap (mimeTypeKey lit) src.mimeType (by resourceKeys) (by resourceSize)) ?_
  refine afterExtras room keys.ext src.ext (by resourceSize) (by resourceKeys)
    (by resourceKeys) (by resourceKeys) ?_
  exact finish_ok (Nat.ne_of_lt cell.2.1)

theorem call_file {l : Locals} {args : List Expr} {d : Nat}
    (src : Source m p fuel v) (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+3 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.i32 wd,.ptr b 0]) :
    Called m depth b l d 344 args (Write.wFile v) :=
  call (fn := Gen.tg3__serialize_file) st cell ev rfl rfl (run src lit st room cell wd)

theorem callFunc_file (wd : Nat) (src : Source m p fuel v)
    (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+3 ≤ 65536) (cell : Cell m b) :
    ∃ out ok K, (∀ n, K ≤ n → callFunc Gen.prog n 344 [p,.int IntTy.i32 wd,.ptr b 0]
      m = .ok (some (status ok),out)) ∧ Post m out b (Write.wFile v) ok := by
  obtain ⟨_,out,ok,ex,post⟩ := run src lit st room cell wd
  obtain ⟨K,result⟩ := callFunc_of_ExS (fn := Gen.tg3__serialize_file) (f := 344)
    (args := [p,.int IntTy.i32 wd,.ptr b 0]) rfl rfl ex
  exact ⟨out,ok,K,result,post⟩
end FileRecord

end GlTF.C.Proofs.Convert.Record
