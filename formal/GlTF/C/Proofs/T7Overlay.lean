import GlTF.C.Proofs.T7Mesh
import GlTF.C.Proofs.T7Decoration

/-! Typed integer and array updates on raw extensions. -/
namespace GlTF.C.Proofs.Convert.Record
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

variable {m : Mem} {p : Val} {b depth fuel wd : Nat} {l : Locals} {args : List Expr} {d : Nat}
  {c : Ctx} {es : Entries} {name ko off : Nat}

def emptyArray (m : Mem) (p : Val) (off : Nat) :=
  ∃ q n, Load m p (.load .ptr (get off)) q ∧ Load m p (intE IntTy.u32 (get (off+8))) (.int IntTy.u32 n) ∧
    (q = .null ∨ (∃ sb so, q = .ptr sb so ∧ n = 0))

def extArray (dst name ko off : Nat) :=
  Stmt.callS (some (dst+1)) 322 [.var dst,keyE name,keyE ko,.load .ptr (get off),
    intE IntTy.u32 (get (off+8))]

theorem emptyStep (src : emptyArray c.orig c.p off) :
    Step c es (extArray c.dst name ko off) es := by
  intro n j vars h tmp
  obtain ⟨q,x,ptr,num,omitField⟩ := src
  let inputs := [Val.ptr c.b 0,.ptr 4096 name,.ptr 4096 ko,q,.int IntTy.u32 x]
  let lc := frameLocals [0,1,2,3,4] inputs
  have args : EvArgs Gen.prog ⟨j,n,false⟩ [.var c.dst,keyE name,keyE ko,.load .ptr (get off),
      intE IntTy.u32 (get (off+8))] inputs :=
    .cons (.var vars.dest) (.cons (.const _) (.cons (.const _)
      (.cons (ptr h.reads vars.input) (.cons (num h.reads vars.input) .nil))))
  have ex : ExS Gen.prog ⟨lc,n,false⟩ Gen.tg3__serialize_ext_int_array.body
      (.ret (some (status true))) ⟨lc,n,false⟩ := by
    rcases omitField with rfl | ⟨a,o,rfl,rfl⟩
    · exact Extension.serialize_ext_int_array_null rfl
    · exact ExS.seq_ret (ExS.ite (bc := true)
        (EvE.lor_false (evLnotPtr (EvE.var (v := .ptr a o) rfl)) rfl
          (EvE.bin (EvE.var (v := .int IntTy.u32 0) rfl)
            (EvE.cast (EvE.const _) rfl) (v := boolVal true) rfl) rfl) rfl (ExS.ret (.const _)))
  refine ⟨true,_,ExS.callS_dst (fn := Gen.tg3__serialize_ext_int_array) args rfl rfl ex,?_⟩
  rw [show restoreStack n n = n from funext fun _ => restore_frame rfl]
  exact ⟨h,fun _ => tmp⟩

theorem negativeStep {i : Int32} (src : Load c.orig c.p (load32 off) (.int IntTy.i32 (wrap32 i)))
    (neg : i.toInt < 0) :
    Step c es (.callS (some c.d) 315 [.var c.dst,keyE name,keyE ko,load32 off]) es := by
  intro n j vars h tmp
  let inputs := [Val.ptr c.b 0,.ptr 4096 name,.ptr 4096 ko,.int IntTy.i32 (wrap32 i)]
  let lc := frameLocals [0,1,2,3] inputs
  have args : EvArgs Gen.prog ⟨j,n,false⟩ [.var c.dst,keyE name,keyE ko,load32 off] inputs :=
    .cons (.var vars.dest) (.cons (.const _) (.cons (.const _) (.cons (src h.reads vars.input) .nil)))
  have cmp := evalBin_lt_i32_toInt _ 0 (w32 i) (by decide)
  rw [toInt_i32_wrap32',toInt_i32_zero,decide_eq_true neg] at cmp
  have ex : ExS Gen.prog ⟨lc,n,false⟩ Gen.tg3__serialize_ext_int.body
      (.ret (some (status true))) ⟨lc,n,false⟩ :=
    ExS.seq_ret (ExS.ite (bc := true) (.bin (.var rfl) (.const _) cmp) rfl (ExS.ret (.const _)))
  refine ⟨true,_,ExS.callS_dst (fn := Gen.tg3__serialize_ext_int) args rfl rfl ex,?_⟩
  rw [show restoreStack n n = n from funext fun _ => restore_frame rfl]
  exact ⟨h,fun _ => tmp⟩

variable {fs : Fields} {e : Write.Ext} {xs : Entries} {nm k : String}

theorem typedInt {i : Int32}
    (cap : c.depth+1 < 65536) (lit : c.orig 4096 = some Gen.literals)
    (nk : key c.orig name nm) (kk : key c.orig ko k)
    (src : Load c.orig c.p (load32 off) (.int IntTy.i32 (wrap32 i)))
    (space : OverlayRoom xs nm) (ne : extKey ∉ names fs) (len : fs.length ≤ 32) :
    Step c (decorated fs e xs) (.callS (some c.d) 315 [.var c.dst,keyE name,keyE ko,load32 off])
      (decorated fs e (Write.setExt nm k (Write.oIdx i) xs)) := by
  by_cases neg : i.toInt < 0
  · simp only [Write.oIdx,ite_eq_left neg,Write.setExt]
    exact negativeStep src neg
  simp only [Write.oIdx,ite_eq_right neg]
  rw [←putDecorated ne]
  intro n j vars h tmp
  let inputs := [Val.ptr c.b 0,.ptr 4096 name,.ptr 4096 ko,.int IntTy.i32 (wrap32 i)]
  let lc := frameLocals [0,1,2,3] inputs
  have args : EvArgs Gen.prog ⟨j,n,false⟩ [.var c.dst,keyE name,keyE ko,load32 off] inputs :=
    .cons (.var vars.dest) (.cons (.const _) (.cons (.const _) (.cons (src h.reads vars.input) .nil)))
  have cmp := evalBin_lt_i32_toInt _ 0 (w32 i) (by decide)
  rw [toInt_i32_wrap32',toInt_i32_zero,decide_eq_false neg] at cmp
  have pinH := ObjPin h
  have rd := pin_reads c.orig n
  have outer : key c.orig 4290 "extensions" := by apply keyOf lit <;> first | rfl | decide
  have limits := limitsOf (e := e) ne len space
  obtain ⟨ok,loc,out,ex,done⟩ := Obj.updateMember (i := 4) (f := 300)
    (args := [.var 4,.var 2,.cast IntTy.i64 (.var 3)]) (l := lc) (k := str k) (w := Write.i32 i)
    pinH cap (Key.transfer outer rd) (Key.transfer nk rd) limits rfl rfl (by
      intro ref mid vp reads child
      rw [show Write.i32 i = .int (IntTy.i32.toInt (wrap32 i)) from congrArg Value.int (toInt_i32_wrap32' i).symm]
      exact child.scalarSet (d := 5) (args := [.var 4,.var 2,.cast IntTy.i64 (.var 3)])
        (by omega) (Key.transfer kk (rd.trans reads)) limits.inner (ScalarInit.int (IntTy.i32.toInt (wrap32 i)))
        (.cons (.var rfl) (.cons (.var rfl) (.cons (.cast (.var (v := .int IntTy.i32 (wrap32 i)) rfl) rfl) .nil))))
  exact ⟨ok,_,ExS.callS_dst (fn := Gen.tg3__serialize_ext_int) args rfl rfl
    (ExS.seq (ExS.ite (bc := false) (.bin (.var rfl) (.const _) cmp) rfl ExS.skip) ex),
    unpin h tmp (Done.restore pinH.stack (Nat.le_refl _) pinH.live pinH.frame done)⟩

theorem typedArray {vs : List Int32}
    (cap : c.depth+1 < 65536) (lit : c.orig 4096 = some Gen.literals)
    (nk : key c.orig name nm) (kk : key c.orig ko k)
    (src : Integers c.orig c.p (.load .ptr (get off)) (intE IntTy.u32 (get (off+8))) vs)
    (space : OverlayRoom xs nm) (ne : extKey ∉ names fs) (len : fs.length ≤ 32) :
    Step c (decorated fs e xs) (extArray c.dst name ko off)
      (decorated fs e (Write.setExt nm k (Write.oInts vs) xs)) := by
  obtain ⟨q,ptr,num,small,rep⟩ := src
  rcases rep with ⟨rfl,omitField⟩ | ⟨nz,sb,so,blk,rfl,low,hm,fields⟩
  · apply emptyStep
    refine ⟨q,0,ptr,num,?_⟩
    rcases omitField with h|⟨a,o,h⟩
    · exact .inl h
    · exact .inr ⟨a,o,h,rfl⟩
  simp only [Write.oInts,Write.oList,ite_eq_right nz]
  rw [←putDecorated ne]
  intro n j vars h tmp
  let inputs := [Val.ptr c.b 0,.ptr 4096 name,.ptr 4096 ko,.ptr sb so,.int IntTy.u32 vs.length]
  let lc := frameLocals [0,1,2,3,4] inputs
  have args : EvArgs Gen.prog ⟨j,n,false⟩ [.var c.dst,keyE name,keyE ko,.load .ptr (get off),
      intE IntTy.u32 (get (off+8))] inputs :=
    .cons (.var vars.dest) (.cons (.const _) (.cons (.const _)
      (.cons (ptr h.reads vars.input) (.cons (num h.reads vars.input) .nil))))
  have cmp := evalBin_eq_u32 vs.length 0 small (by decide)
  rw [decide_eq_false (show vs.length ≠ 0 by simpa using nz)] at cmp
  have pinH := ObjPin h
  have rd := pin_reads c.orig n
  have outer : key c.orig 4290 "extensions" := by apply keyOf lit <;> first | rfl | decide
  have limits := limitsOf (e := e) ne len space
  obtain ⟨ok,loc,out,ex,done⟩ := Obj.updateMember (i := 5) (f := 321)
    (args := [.var 5,.var 2,.var 3,.var 4]) (l := lc) (k := str k) (w := .array (vs.map Write.i32))
    pinH cap (Key.transfer outer rd) (Key.transfer nk rd) limits rfl rfl (by
      intro ref mid vp reads child
      apply child.numbers cap (Key.transfer kk (rd.trans reads)) limits.inner low
        (((rd.trans reads) sb low (by simp [hm])).trans hm) fields (by simpa using small) (by simpa using nz)
      rw [List.length_map]
      exact .cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) .nil))))
  exact ⟨ok,_,ExS.callS_dst (fn := Gen.tg3__serialize_ext_int_array) args rfl rfl
    (ExS.seq (ExS.ite (bc := false) (EvE.lor_false (evLnotPtr (EvE.var (v := .ptr sb so) rfl)) rfl
      (EvE.bin (EvE.var rfl) (EvE.cast (EvE.const _) rfl) cmp) rfl) rfl ExS.skip) ex),
    unpin h tmp (Done.restore pinH.stack (Nat.le_refl _) pinH.live pinH.frame done)⟩

namespace Scene
variable {v : Write.WScene}
structure Source (m : Mem) (p : Val) (fuel : Nat) (v : Write.WScene) : Prop where
  name : StringAt m p (get 0) v.name
  nodes : Integers m p (.load .ptr (get 16)) (intE IntTy.u32 (get 24)) v.core.nodes
  ext : ExtAt m p fuel (get 48) v.ext
  emitters : Integers m p (.load .ptr (get 32)) (intE IntTy.u32 (get 40)) v.core.audioEmitters
  space : OverlayRoom (Write.rawExts v.ext) "KHR_audio"

theorem run (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+3 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_scene.body (Write.wScene v) := by
  let c : Ctx := {orig := m,p,b,depth,wd}
  let l := frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0]
  have vars : Vars c l := ⟨rfl,rfl,rfl,by simp [c],by simp [c],.inl rfl⟩
  have cap : c.depth+1 < 65536 := by simp [c]; omega
  have ky : key m 5950 "nodes" := by apply keyOf lit <;> first | rfl | decide
  have first := strStep (c := c) (fs := []) (by omega) (Keys.ofLiterals lit).name src.name (by decide) (by decide)
  rw [Write.wScene]
  refine start vars st cell (fun _ _ _ _ _ => rfl) (by simp [Temp,c]) first ?_
  refine thenStep (intsStep cap ky src.nodes (by recordKeys) (by recordSize)) ?_
  refine afterExtras room (Keys.ofLiterals lit).ext src.ext (by recordSize)
    (by recordKeys) (by recordKeys) (by recordKeys) ?_
  have n5546 : key m 5546 "KHR_audio" := by apply keyOf lit <;> first | rfl | decide
  have k5956 : key m 5956 "emitters" := by apply keyOf lit <;> first | rfl | decide
  refine thenStep (typedArray (e := v.ext) (off := 32) (by change c.depth+1 < 65536; omega) lit
    n5546 k5956 src.emitters src.space (by recordKeys) (by recordSize)) ?_
  exact finish_ok (Nat.ne_of_lt cell.2.1)

theorem call_scene (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+3 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.i32 wd,.ptr b 0]) :
    Called m depth b l d 362 args (Write.wScene v) :=
  call (fn := Gen.tg3__serialize_scene) st cell ev rfl rfl (run src lit st room cell wd)

end Scene
end GlTF.C.Proofs.Convert.Record
