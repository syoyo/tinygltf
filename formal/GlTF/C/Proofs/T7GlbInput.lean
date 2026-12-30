import GlTF.C.Proofs.T7GlbLayout
import GlTF.C.Proofs.T7WriteJson

/-! Selection of buffer zero and allocation of the two GLB scratch slots. -/
namespace GlTF.C.Proofs.PublicWrite
open GlTF GlTF.C Convert Convert.Record
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def first := Expr.load .ptr (.field (.var 0) 40)
def count := Expr.load (.int IntTy.u32) (.field (.var 0) 48)
def dataField := Expr.field (.index first (.const (.int IntTy.i32 0)) 128) 24
def dataPtr := Expr.load .ptr (.field dataField 0)
def dataLen := Expr.load (.int IntTy.u64) (.field dataField 8)
def nonempty := Expr.bin .gt (some IntTy.u32) count (.cast IntTy.u32 (.const (.int IntTy.i32 0)))
def useData := Expr.land (.land nonempty first) dataPtr
def selectBin := Stmt.ite useData (.seq (.set 15 dataPtr) (.set 16 dataLen)) .skip
def zeroLen := Expr.cast IntTy.u64 (.const (.int IntTy.i32 0))
def initTotal := Stmt.store (.int IntTy.u64) totalPtr zeroLen

theorem binary_eq : binaryOutput =
    .seq (.ext (.stack 48) (some 11) []) (.seq (.ext (.stack 8) (some 12) [])
    (.seq (.set 15 (.const .null)) (.seq (.set 16 zeroLen)
    (.seq selectBin (.seq initTotal makeLayout))))) := by rfl

def BinInput (m : Mem) (model : Val) (bs : Block) :=
  ∃ n, Load m model count (.int IntTy.u32 n) ∧ n < 4294967296 ∧
    ((n = 0 ∧ bs = []) ∨ (0 < n ∧ ((Load m model first .null ∧ bs = []) ∨
      ∃ a o, Load m model first (.ptr a o) ∧
        ((Load m model dataPtr .null ∧ bs = []) ∨
        ∃ s t, Load m model dataPtr (.ptr s t) ∧ Load m model dataLen (.int IntTy.u64 bs.length) ∧
          BinAt m (.ptr s t) bs))))

variable {orig m : Mem} {l : Locals} {model opt err : Val} {js bin : Block}
  {p q tmp depth : Nat} {wide : Bool}

theorem selectResult (src : BinInput orig model bin) (rd : Reads orig m) (h0 : l 0 = some model)
    (hp : l 15 = some .null) (hn : l 16 = some (.int IntTy.u64 0)) :
    ∃ loc bv, ExS Gen.prog ⟨l,m,false⟩ selectBin .normal ⟨loc,m,false⟩ ∧
      (∀ i, i ≠ 15 → i ≠ 16 → loc i = l i) ∧ loc 15 = some bv ∧
      loc 16 = some (.int IntTy.u64 bin.length) ∧ BinAt m bv bin := by
  obtain ⟨n,num,bound,src⟩ := src
  have test : EvE Gen.prog ⟨l,m,false⟩ nonempty (boolVal (decide (0 < n))) :=
    .bin (num rd h0) (.cast (.const _) rfl) (evalBin_gt_u32 _ _ bound (by decide))
  have skip (empty : bin = []) (ev : EvE Gen.prog ⟨l,m,false⟩ useData (boolVal false)) :
      ExS Gen.prog ⟨l,m,false⟩ selectBin .normal ⟨l,m,false⟩ ∧
      (∀ i : Nat, i ≠ 15 → i ≠ 16 → l i = l i) ∧ l 15 = some .null ∧
      l 16 = some (.int IntTy.u64 bin.length) ∧ BinAt m .null bin := by
    subst bin
    exact ⟨ExS.ite (bc := false) ev rfl ExS.skip,fun _ _ _ => rfl,hp,hn,.inl ⟨rfl,rfl⟩⟩
  rcases src with ⟨rfl,empty⟩ | ⟨pos,rows⟩
  · exact ⟨_,_,skip empty (.land_false (.land_false test rfl) rfl)⟩
  rw [decide_eq_true pos] at test
  rcases rows with ⟨null,empty⟩ | ⟨a,o,ptr,rest⟩
  · exact ⟨_,_,skip empty (.land_false (.land_true (bb := false) test rfl (null rd h0) rfl) rfl)⟩
  have row := EvE.land_true (bb := true) test rfl (ptr rd h0) rfl
  rcases rest with ⟨null,empty⟩ | ⟨s,t,data,len,atBin⟩
  · exact ⟨_,_,skip empty (.land_true row rfl (null rd h0) rfl)⟩
  have val := data rd h0
  have len' := len (l := l.upd 15 (.ptr s t)) rd (by simp [h0])
  exact ⟨_,_,ExS.ite (bc := true) (.land_true (bb := true) row rfl val rfl) rfl
    (ExS.seq (ExS.set val) (ExS.set len')),fun i h g => by simp [h,g],by simp,by simp,atBin.keep rd⟩

def scratch (m : Mem) (d : Nat) :=
  (m.upd (stackSlot d) (List.replicate 48 0)).upd (stackSlot (d+1)) (List.replicate 8 0)

theorem clearTotal {a : Nat} (ht : l 12 = some (.ptr a 0)) (hm : m a = some (List.replicate 8 0)) :
    ExS Gen.prog ⟨l,m,false⟩ initTotal .normal ⟨l,m,false⟩ := by
  have eq : m.upd a emptySlot = m := by
    funext i
    by_cases h : i = a
    · subst i; rw [Mem.upd_same,hm]; rfl
    · simp [h]
  refine ExS.store (totalAddr ht hm) (.cast (v := .int IntTy.u64 0) (.const _) rfl) rfl ?_
  simpa [store,writeBytes,hm,show IntTy.u64.bytes = 8 by rfl,encodeLE_length,emptySlot] using congrArg Res.ok eq

end GlTF.C.Proofs.PublicWrite
