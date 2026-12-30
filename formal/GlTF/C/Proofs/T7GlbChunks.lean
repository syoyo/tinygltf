import GlTF.C.Proofs.T7GlbPad
import GlTF.C.Proofs.T7Output

/-! The payload copies, optional BIN chunk and GLB publication. -/
namespace GlTF.C.Proofs.PublicWrite
open GlTF GlTF.C Convert
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def binStep := Stmt.ite (.load (.int IntTy.i32) (.field (.var 11) 36)) (chunk 16 24 0 15 16) .skip

def pack := Stmt.seq headerCall
  (.seq (.memcpy (pos (field64 0)) (.var 7) (.var 9))
    (.seq (.seq (.set 14 (.var 9)) (pad 0 8 32)) (.seq binStep (publish 17 13))))

def container (f : Glb.Frame) (total : Nat) (js bin : Block) :=
  Write.glbHeader f total ++ padded js f.jsonLen 32 ++
    if f.hasBin then Write.binHeader f ++ padded bin f.binLen 0 else []

def BinAt (m : Mem) (v : Val) (bs : Block) :=
  (bs = [] ∧ v = .null) ∨ ∃ s o blk, v = .ptr s o ∧ s < stackBlockBase ∧ m s = some blk ∧
    o+bs.length ≤ blk.length ∧ (blk.drop o).take bs.length = bs

variable {m n : Mem} {l : Locals} {f : Glb.Frame} {a d tmp total p q : Nat}
  {js bin data tail : Block} {bv : Val} {wide : Bool}

theorem BinAt.keep (h : BinAt m bv bin)
    (fr : ∀ i, i < stackBlockBase → (m i).isSome → n i = m i) : BinAt n bv bin := by
  rcases h with h|⟨s,o,b,e,low,hm,rest⟩
  · exact .inl h
  exact .inr ⟨s,o,b,e,low,(fr s low (by simp [hm])).trans hm,rest⟩

theorem containerSize (h : Layout f total js.length bin.length) :
    (container f total js bin).length = total := by
  have lens : (Write.binHeader f).length = hdrOf f.is64 := by
    cases w : f.is64 <;> simp [Write.binHeader,w,Glb.encLE_length,hdrOf]
  have := h.json
  have := h.bin
  cases e : f.hasBin
  · obtain ⟨_,_,_⟩ := h.absent e
    simp [container,e,padded,headerSize h]; omega
  · obtain ⟨_,_⟩ := h.present e
    simp [container,e,padded,headerSize h,lens]; omega

theorem containerSpec (h : Glb.layout js.length bin.length wide = some (f,total)) :
    Write.glbBytes js bin wide = some (container f total js bin) := by
  rw [Write.glbBytes,h]; rfl

theorem packResult (layout : Glb.layout js.length bin.length wide = some (f,total))
    (slots : Outputs m p q) (hd : m d = some (List.replicate total 0)) (low : d < stackBlockBase)
    (hf : m a = some (frameBytes f tail)) (ad : a ≠ d)
    (ht : m tmp = some data) (tk : data.take js.length = js) (safe : tmp < stackBlockBase)
    (dp : d ≠ p) (dq : d ≠ q) (tp : tmp ≠ p) (tq : tmp ≠ q) (dt : d ≠ tmp)
    (binAt : BinAt m bv bin) (fresh : ∀ o, bv ≠ .ptr d o)
    (lp : l 2 = some (.ptr p 0)) (lq : l 3 = some (.ptr q 0))
    (ltmp : l 7 = some (.ptr tmp 0)) (lj : l 9 = some (.int IntTy.u64 js.length))
    (la : l 11 = some (.ptr a 0)) (lt : l 13 = some (.int IntTy.u64 total))
    (lv : l 15 = some bv) (lk : l 16 = some (.int IntTy.u64 bin.length))
    (ld : l 17 = some (.ptr d 0)) :
    ∃ loc out, ExS Gen.prog ⟨l,m,false⟩ pack (resultCode 0) ⟨loc,out,false⟩ ∧
      Delivered out p q (container f total js bin) ∧ out tmp = none := by
  have h := layoutFacts layout
  have hdr := writeHeaders h hd hf ad.symm ld la lt
  have view := frameView f tail
  have size := view.len
  obtain ⟨bound,jb,kb,_⟩ := h.bounds
  have jo : Fld (frameBytes f tail) 0 f.jsonOff := ⟨by omega,view.joff,by omega⟩
  have jl : Fld (frameBytes f tail) 8 f.jsonLen := ⟨by omega,view.jlen,by omega⟩
  let rest := if f.hasBin then Write.binHeader f ++ List.replicate f.binLen 0 else []
  have dataLen : 0+js.length ≤ data.length := by have := congrArg List.length tk; simp at this; omega
  obtain ⟨mid,copy,padRun⟩ := copyChunk (tail := rest) ad hf la ld jo jl (by omega)
    (.inl rfl) (headerSize h) h.json dt.symm ht ltmp lj dataLen tk
  let pre := Write.glbHeader f total ++ padded js f.jsonLen 32
  let lc := counter l f.jsonLen
  let x := m.upd d (pre ++ rest)
  have fa : x a = some (frameBytes f tail) := by simp [x,ad,hf]
  have cond : EvE Gen.prog ⟨lc,x,false⟩ (.load (.int IntTy.i32) (.field (.var 11) 36))
      (.int IntTy.i32 (b2n f.hasBin)) :=
    evLoadIntAt lc x false _ a 36 _ IntTy.i32 4 _ (evField0 (by simp [lc,counter,la]) fa (by omega))
      rfl fa (by omega) (by cases f.hasBin <;> decide) view.hbn
  let y := m.upd d (container f total js bin)
  have binRun : ∃ i, ExS Gen.prog ⟨lc,x,false⟩ binStep .normal ⟨counter l i,y,false⟩ := by
    cases hb : f.hasBin
    · rw [hb] at cond
      have eq : x = y := by simp [x,rest,y,pre,container,hb]
      rw [← eq]
      exact ⟨_,ExS.ite (bc := false) cond rfl ExS.skip⟩
    · rw [hb] at cond
      obtain ⟨off,_⟩ := h.present hb
      have bo : Fld (frameBytes f tail) 16 f.binOff := ⟨by omega,view.boff,by omega⟩
      have bl : Fld (frameBytes f tail) 24 f.binLen := ⟨by omega,view.blen,by omega⟩
      have len : (pre ++ Write.binHeader f).length = f.binOff := by
        have := h.json
        cases w : f.is64 <;> simp [pre,padded,headerSize h,Write.binHeader,w,Glb.encLE_length,off,hdrOf] <;> omega
      rcases binAt with empty | ⟨s,o,blk,ptr,_,src,cap,take⟩
      · rw [empty.1] at layout
        unfold Glb.layout at layout
        cases wide <;> simp only [List.length_nil,Bool.false_eq_true,↓reduceIte] at layout <;>
          split at layout <;> cases layout <;> contradiction
      have sd : s ≠ d := by intro e; exact fresh o (e ▸ ptr)
      obtain ⟨mid',copy',pad'⟩ := copyChunk (l := lc) (tail := []) (src := 15) (size := 16)
        ad hf (by simp [lc,counter,la]) (by simp [lc,counter,ld]) bo bl (by omega) (.inr rfl)
        len h.bin sd src (by simp [lc,counter,lv,ptr]) (by simp [lc,counter,lk]) cap take
      refine ⟨f.binLen,ExS.ite (bc := true) cond rfl ?_⟩
      simpa [x,rest,y,pre,container,hb,lc,counter,chunk] using ExS.seq copy' pad'
  obtain ⟨i,ex⟩ := binRun
  have slots' : Outputs y p q := slots.keep (by simp [y,dp.symm]) (by simp [y,dq.symm])
  obtain ⟨out,pub,post⟩ := publishResult (blk := data) (l := counter l i) (data := 17) (len := 13)
    (bs := container f total js bin) slots' low (by simp [y]) (by simp [y,dt.symm,ht]) safe
    dp dq tp tq dt (by simp [counter,lp]) (by simp [counter,lq]) (by simp [counter,ltmp])
    (by simp [counter,ld]) (by simp [counter,lt,containerSize h])
  exact ⟨_,out,ExS.seq hdr (ExS.seq copy (ExS.seq padRun (ExS.seq ex pub))),post⟩

end GlTF.C.Proofs.PublicWrite
