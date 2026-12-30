import GlTF.C.Proofs.T7WriteEntry
import GlTF.C.Proofs.T7SerTop

/-! Calling the compact and pretty stringifiers from the public writer. -/
namespace GlTF.C.Proofs.PublicWrite
open GlTF GlTF.C GlTF.Json Convert
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def render := Stmt.ite (.load (.int IntTy.i32) (.field (.var 4) 0))
  (.callS (some 7) 298 [.var 6,.const (.int IntTy.i32 2),.var 8])
  (.callS (some 7) 297 [.var 6,.var 8])

def text (fmt : Binary64 → Block) (pretty : Nat) (v : Value) :=
  Write.dump fmt (if pretty = 0 then 0 else 2) 0 v

structure Printable (m : Mem) (v : Value) (fmt : Binary64 → Block) (pretty : Nat) : Prop where
  literals : m 4096 = some Gen.literals
  fmt_eq : fmt = Dtoa.canonicalFmt
  numberFit : IntFit v = true
  rank : vfValRank v < 32768
  size : (text fmt pretty v).length + 1048576 < 18446744073709551616

def Rendered (m n : Mem) (sz : Nat) (r : Val) (bs : Block) :=
  (∀ i, stackBlockBase ≤ i → m i = none → n i = none) ∧ Preserved m n sz sz ∧
    ((r = .null ∧ OLenVal n (some (sz,0)) 0) ∨
      (∃ d blk, r = .ptr d 0 ∧ n d = some blk ∧ blk.take bs.length = bs ∧ Fresh m d) ∧
      OLenVal n (some (sz,0)) bs.length)

variable {m orig n : Mem} {l : Locals} {b sz depth pretty : Nat} {ids : List Nat}
  {v : Value} {fmt : Binary64 → Block} {r : Val} {bs : Block}

def liveSet (m : Mem) (x : Nat) := (m x).isSome ∧ x ≠ allocMetaBlockId

theorem restoreResult (high : stackBlockBase ≤ sz) (live : (m sz).isSome)
    (fr : ∀ x, liveSet m x → (∀ a o, some (sz,0) = some (a,o) → x ≠ a) → n x = m x)
    (hp : (r = .null ∧ OLenVal n (some (sz,0)) 0) ∨
      (∃ d blk, r = .ptr d 0 ∧ n d = some blk ∧ blk.take bs.length = bs ∧ d < stackBlockBase ∧
        ¬ (liveSet m d ∧ ∀ a o, some (sz,0) = some (a,o) → d ≠ a)) ∧
      OLenVal n (some (sz,0)) bs.length) :
    Rendered m (restoreStack m n) sz r bs := by
  have keep {k : Nat} (h : OLenVal n (some (sz,0)) k) : OLenVal (restoreStack m n) (some (sz,0)) k := by
    simpa [OLenVal,restore_live live] using h
  refine ⟨fun _ hi empty => restore_new hi empty,fun x used ne _ nm => (restore_live used).trans (fr x ⟨used,nm⟩ (by simpa using ne)),?_⟩
  rcases hp with ⟨null,len⟩ | ⟨⟨d,blk,ptr,hd,tk,low,h⟩,len⟩
  · exact .inl ⟨null,keep len⟩
  refine .inr ⟨⟨d,blk,ptr,(restore_heap low).trans hd,tk,low,?_⟩,keep len⟩
  cases e : m d with
  | none => rfl
  | some _ => exact False.elim (h ⟨⟨by simp [e],lowMeta low⟩,by simp; omega⟩)

theorem renderCall (st : StackPrefix m depth) (room : depth+7 ≤ 65536)
    (tree : Tree orig m b v ids) (cap : Room m sz 8)
    (high : stackBlockBase ≤ sz) (nm : sz ≠ allocMetaBlockId)
    (root : l 6 = some (.ptr b 0)) (len : l 8 = some (.ptr sz 0))
    (mode : EvE Gen.prog ⟨l,m,false⟩ (.load (.int IntTy.i32) (.field (.var 4) 0)) (.int IntTy.i32 pretty))
    (print : Printable m v fmt pretty) :
    ∃ r out, ExS Gen.prog ⟨l,m,false⟩ render .normal ⟨l.upd 7 r,out,false⟩ ∧
      Rendered m out sz r (text fmt pretty v) := by
  obtain ⟨blk,hblk,hcap⟩ := cap
  obtain ⟨lit,fmtEq,fit,bud,size⟩ := print
  have live : ∀ x, liveSet m x → ∃ blk, m x = some blk := by
    intro x h
    exact Option.isSome_iff_exists.mp h.1
  have safe : ∀ x, liveSet m x → x ≠ allocMetaBlockId := fun _ h => h.2
  have ls : liveSet m 4096 := ⟨by simp [lit],by decide⟩
  have hs : ∀ x ∈ ids, liveSet m x := fun x h => ⟨tree.val.ids_live x h,lowMeta (tree.fresh x h).1⟩
  have vb : liveSet m b := ⟨tree.live,valAt_meta' tree.val⟩
  have olen : ∀ a o, some (sz,0) = some (a,o) → ∃ data, m a = some data ∧ o+8 ≤ data.length := by
    rintro a o eq; cases eq; exact ⟨_,hblk,hcap⟩
  have sl : ∀ a o, some (sz,0) = some (a,o) → liveSet m a := by
    rintro a o eq; cases eq; exact ⟨by simp [hblk],nm⟩
  have scratch := SerScratch.nested st room
  by_cases h : pretty = 0
  · subst pretty
    obtain ⟨ret,_,out,body,fr,hp⟩ := stringify_body_ex
      (lc := frameLocals [0,1] [.ptr b 0,.ptr sz 0]) (ol := some (sz,0)) rfl rfl scratch
      live safe lit ls fmtEq tree.val hs vb fit bud size olen sl
    exact ⟨ret,_,ExS.ite (bc := false) mode rfl
      (ExS.callS_dst (fn := Gen.tg3json_stringify) (.cons (.var root) (.cons (.var len) .nil))
        rfl rfl body),restoreResult high (by simp [hblk]) fr hp⟩
  · simp only [text,ite_eq_right h] at size ⊢
    obtain ⟨ret,_,out,body,fr,hp⟩ := stringify_pretty_body_ex
      (lc := frameLocals [0,1,2] [.ptr b 0,.int IntTy.i32 2,.ptr sz 0]) (ol := some (sz,0))
      (indRaw := 2) rfl rfl rfl scratch live safe lit ls fmtEq tree.val hs vb fit bud
      (by decide) size olen sl
    exact ⟨ret,_,ExS.ite (bc := true) mode (by simp [truthy,h])
      (ExS.callS_dst (fn := Gen.tg3json_stringify_pretty) (.cons (.var root)
        (.cons (.const _) (.cons (.var len) .nil))) rfl rfl body),
      restoreResult high (by simp [hblk]) fr hp⟩

end GlTF.C.Proofs.PublicWrite
