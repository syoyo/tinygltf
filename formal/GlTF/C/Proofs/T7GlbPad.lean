import GlTF.C.Proofs.T7GlbHeader
import GlTF.C.Proofs.T3Arena

/-! The two GLB padding loops, including zero iterations. -/
namespace GlTF.C.Proofs.PublicWrite
open GlTF GlTF.C
set_option maxHeartbeats 4000000

def field64 (o : Nat) := Expr.load (.int IntTy.u64) (.field (.var 11) o)
def pos (e : Expr) := Expr.index (.var 17) e 1
def pad (off len byte : Nat) := Stmt.loop
  (.ite (.bin .lt (some IntTy.u64) (.var 14) (field64 len))
    (.store (.int IntTy.u8)
      (pos (.bin .add (some IntTy.u64) (field64 off) (.var 14)))
      (.cast IntTy.u8 (.const (.int IntTy.i32 byte)))) .brk)
  (.set 14 (.cast IntTy.u64 (.bin .add (some IntTy.u64)
    (.cast IntTy.u64 (.var 14)) (.const (.int IntTy.u64 1)))))

theorem padJson : Gen.tg3_write_to_memory_loop0 = pad 0 8 32 := by rfl
theorem padBin : Gen.tg3_write_to_memory_loop1 = pad 16 24 0 := by rfl

variable {m : Mem} {l : Locals} {d a off len start width i byte : Nat} {blk pre tail : Block}

theorem putBytes {body old : Block} (hm : m d = some (pre ++ old ++ tail))
    (size : old.length = body.length) :
    writeBytes m d pre.length body = .ok (m.upd d (pre ++ body ++ tail)) := by
  have take : (pre ++ old ++ tail).take pre.length = pre := by simp
  have drop : (pre ++ old ++ tail).drop (pre.length + body.length) = tail := by
    rw [← size,← List.length_append]; simp
  have bound : pre.length + body.length ≤ (pre ++ old ++ tail).length := by simp [size]
  simp only [writeBytes,hm,bound,↓reduceIte,take,drop]

theorem read64 (ha : l 11 = some (.ptr a 0)) (hm : m a = some blk)
    (h : Fld blk off start) : EvE Gen.prog ⟨l,m,false⟩ (field64 off) (.int IntTy.u64 start) :=
  evLoadFld (evField0 ha hm (by have := h.1; omega)) hm h

theorem destPos {e : Expr} (hd : l 17 = some (.ptr d 0)) (hm : m d = some blk)
    (ev : EvE Gen.prog ⟨l,m,false⟩ e (.int IntTy.u64 start)) (bound : start ≤ blk.length) :
    EvE Gen.prog ⟨l,m,false⟩ (pos e) (.ptr d start) :=
  EvE.index (.var hd) ev (by
    change ptrAddN m (.ptr d 0) (start*1) = _
    simp [ptrAddN,hm,bound])

def counter (l : Locals) (i : Nat) := l.upd 14 (.int IntTy.u64 i)

theorem padding (ne : a ≠ d) (hm : m a = some blk)
    (ha : l 11 = some (.ptr a 0)) (hd : l 17 = some (.ptr d 0))
    (hs : Fld blk off start) (hw : Fld blk len width)
    (small : start+width < 18446744073709551616) (c : byte = 32 ∨ byte = 0)
    (n : Nat) (count : i+n = width) (hp : pre.length = start+i) :
    ExS Gen.prog ⟨counter l i,m.upd d (pre ++ List.replicate n 0 ++ tail),false⟩
      (pad off len byte) .normal
      ⟨counter l width,m.upd d (pre ++ List.replicate n byte.toUInt8 ++ tail),false⟩ := by
  induction n generalizing i pre with
  | zero =>
    simp only [Nat.add_zero] at count
    subst i
    let x := m.upd d (pre ++ List.replicate 0 0 ++ tail)
    have test := aevLtU64 (a := .var 14) (x := width) (.var (by simp [counter]))
      (read64 (a := a) (l := counter l width) (m := x) (by simp [counter,ha]) (by simp [x,ne,hm]) hw)
      (by omega) (by omega)
    rw [decide_eq_false (by omega)] at test
    exact ExS.loop_brk (ExS.ite (bc := false) test rfl ExS.brk)
  | succ n ih =>
    let block := pre ++ List.replicate (n+1) 0 ++ tail
    let x := m.upd d block
    let lc := counter l i
    have e : EvE Gen.prog ⟨lc,x,false⟩ (.var 14) (.int IntTy.u64 i) := .var (by simp [lc,counter])
    have fa : lc 11 = some (.ptr a 0) := by simp [lc,counter,ha]
    have fx : x a = some blk := by simp [x,ne,hm]
    have test := aevLtU64 e (read64 fa fx hw) (by omega) (by omega)
    rw [decide_eq_true (by omega)] at test
    have addr := destPos (blk := block) (d := d) (by simp [lc,counter,hd]) (by simp [x])
      (aevAddU64 (read64 fa fx hs) e (by omega) (by omega) (by omega)) (by simp [block,hp])
    have val : EvE Gen.prog ⟨lc,x,false⟩ (.cast IntTy.u8 (.const (.int IntTy.i32 byte)))
        (.int IntTy.u8 byte) := by rcases c with rfl|rfl <;> exact .cast (.const _) rfl
    let next := pre ++ [byte.toUInt8]
    let y := m.upd d (next ++ List.replicate n 0 ++ tail)
    have storeOk : store x (.int IntTy.u8) (.ptr d (start+i)) (.int IntTy.u8 byte) = .ok y := by
      have bx : x d = some (pre ++ [0] ++ (List.replicate n 0 ++ tail)) := by
        simp [x,block,List.replicate_succ]
      have wr := putBytes (body := [byte.toUInt8]) bx rfl
      rw [hp] at wr
      have enc : encodeLE 1 byte = [byte.toUInt8] := by rcases c with rfl | rfl <;> rfl
      simpa [store,show IntTy.u8.bytes = 1 by rfl,enc,y,x,next] using wr
    have inc := aevCastU64 (aevAddU64
      (aevCastU64 (EvE.var (s := ⟨lc,y,false⟩) (i := 14) (v := .int IntTy.u64 i) (by simp [lc,counter])) (by omega))
      (EvE.const (.int IntTy.u64 1)) (by omega) (by decide) (by omega)) (by omega)
    refine ExS.loop_next (ExS.ite (bc := true) test rfl (ExS.store addr val rfl storeOk))
      (.inl rfl) (ExS.set inc) ?_
    simpa [pad,counter,lc,next,y,List.replicate_succ] using
      ih (i := i+1) (pre := next) (by omega) (by simp [next,hp,Nat.add_assoc])


def chunk (off len byte src size : Nat) := Stmt.seq
  (.memcpy (pos (field64 off)) (.var src) (.var size))
  (.seq (.set 14 (.var size)) (pad off len byte))

def padded (bytes : Block) (width byte : Nat) :=
  bytes ++ List.replicate (width-bytes.length) byte.toUInt8

theorem copyChunk {s o src size : Nat} {data bytes : Block}
    (ne : a ≠ d) (hm : m a = some blk)
    (ha : l 11 = some (.ptr a 0)) (hd : l 17 = some (.ptr d 0))
    (hs : Fld blk off start) (hw : Fld blk len width)
    (small : start+width < 18446744073709551616) (c : byte = 32 ∨ byte = 0)
    (hp : pre.length = start) (cap : bytes.length ≤ width)
    (sn : s ≠ d) (hm' : m s = some data) (hsrc : l src = some (.ptr s o))
    (hn : l size = some (.int IntTy.u64 bytes.length))
    (bound : o+bytes.length ≤ data.length) (tk : (data.drop o).take bytes.length = bytes) :
    ∃ mid, ExS Gen.prog ⟨l,m.upd d (pre ++ List.replicate width 0 ++ tail),false⟩
      (.memcpy (pos (field64 off)) (.var src) (.var size)) .normal mid ∧
    ExS Gen.prog mid (.seq (.set 14 (.var size)) (pad off len byte)) .normal
      ⟨counter l width,m.upd d (pre ++ padded bytes width byte ++ tail),false⟩ := by
  let block := pre ++ List.replicate width 0 ++ tail
  let x := m.upd d block
  let after := pre ++ bytes ++ List.replicate (width-bytes.length) 0 ++ tail
  have fx : x a = some blk := by simp [x,ne,hm]
  have dest := destPos (d := d) (blk := block) hd (by simp [x]) (read64 ha fx hs)
    (by simp [block,hp])
  have copy : memcpyMem x (.ptr d start) (.ptr s o) bytes.length = .ok (m.upd d after) := by
    have split : x d = some (pre ++ List.replicate bytes.length 0 ++
        (List.replicate (width-bytes.length) 0 ++ tail)) := by
      simp [x,block,← List.append_assoc]
      rw [List.append_assoc pre,← repJoin,Nat.add_sub_of_le cap]
    have wr := putBytes (body := bytes) split (by simp)
    rw [hp] at wr
    have sx : x s = some data := by simp [x,sn,hm']
    simp only [memcpyMem,sn.symm, false_and,↓reduceIte,readBytes,sx,bound,tk]
    simpa [x,after] using wr
  refine ⟨_,ExS.memcpy dest (.var hsrc) (.var hn) rfl copy,ExS.seq (ExS.set (.var hn)) ?_⟩
  simpa [counter,after,padded] using padding (pre := pre ++ bytes) (tail := tail)
    ne hm ha hd hs hw small c (width-bytes.length) (Nat.add_sub_of_le cap) (by simp [hp])

end GlTF.C.Proofs.PublicWrite
