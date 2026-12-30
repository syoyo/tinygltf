import GlTF.C.Proofs.Layout
import GlTF.Write

/-! GLB layout facts and the exact bytes after writing the headers. -/
namespace GlTF.C.Proofs.PublicWrite
open GlTF GlTF.C GlTF.Glb
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

structure Layout (f : Glb.Frame) (total j k : Nat) : Prop where
  limit : total ≤ limitOf f.is64
  start : f.jsonOff = startOf f.is64 + hdrOf f.is64
  json : j ≤ f.jsonLen
  bin : k ≤ f.binLen
  present : f.hasBin = true → f.binOff = f.jsonOff + f.jsonLen + hdrOf f.is64 ∧ total = f.binOff + f.binLen
  absent : f.hasBin = false → f.binOff = 0 ∧ f.binLen = 0 ∧ total = f.jsonOff + f.jsonLen

variable {f : Glb.Frame} {total j k : Nat} {wide : Bool}

theorem layoutFacts (h : Glb.layout j k wide = some (f,total)) : Layout f total j k := by
  unfold Glb.layout at h
  dsimp only at h
  cases wide <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
    split at h <;> try contradiction
  all_goals
    split at h
    · cases h; constructor <;> simp [limitOf,startOf,hdrOf,align4] <;> unfold align4 at * <;> omega
    · split at h
      · contradiction
      · cases h; constructor <;> simp [limitOf,startOf,hdrOf,align4] <;> unfold align4 at * <;> omega

theorem frameView (f : Glb.Frame) (t : Block) : FrameAt (frameBytes f t) f := by
  constructor <;> first | rfl | simp

def filled (pre : Block) (total : Nat) := pre ++ List.replicate (total-pre.length) 0

theorem extend (pre : Block) (total atOff : Nat) (bytes : Block) (h : atOff = pre.length) :
    splice (filled pre total) atOff bytes = filled (pre ++ bytes) total := by
  subst atOff
  simp [splice,filled,Nat.sub_sub]

theorem repJoin (a b : Nat) (x : UInt8) : List.replicate (a+b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]

theorem gap (pre : Block) (total n : Nat) (h : pre.length+n ≤ total) :
    filled pre total = filled (pre ++ List.replicate n 0) total := by
  unfold filled
  rw [List.length_append,List.length_replicate,List.append_assoc,← repJoin]
  congr 2; omega

def zeros (f : Glb.Frame) (total : Nat) :=
  Write.glbHeader f total ++ List.replicate f.jsonLen 0 ++
    if f.hasBin then Write.binHeader f ++ List.replicate f.binLen 0 else []

def headers (f : Glb.Frame) (total : Nat) :=
  let magic := splice (List.replicate total 0) 0 [103,108,84,70]
  if f.is64 then hdr64Bytes f total magic else hdr32Bytes f total magic

theorem enc_eq (n x : Nat) : encodeLE n x = encLE n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [encodeLE,encLE,ih]

theorem headerSize (h : Layout f total j k) : (Write.glbHeader f total).length = f.jsonOff := by
  rw [Write.glbHeader,h.start]
  cases f.is64 <;> simp [encLE_length,startOf,hdrOf]

theorem headBytes (h : Layout f total j k) : headers f total = zeros f total := by
  have off := h.start
  have magic : splice (List.replicate total 0) 0 [103,108,84,70] =
      filled (encLE 4 0x46546C67) total := by
    change splice (filled [] total) 0 [103,108,84,70] = _
    rw [extend [] total 0 _ rfl]; rfl
  have pre : (let blk := splice (List.replicate total 0) 0 [103,108,84,70]
      let b0 := splice blk 4 (encodeLE 4 (if f.is64 then 3 else 2))
      let b1 := splice b0 8 (encodeLE (if f.is64 then 8 else 4) total)
      let b2 := splice b1 (f.jsonOff - hdrOf f.is64) (encodeLE (if f.is64 then 8 else 4) f.jsonLen)
      splice b2 (f.jsonOff - 4) (encodeLE 4 chunkTypeJSON)) = filled (Write.glbHeader f total) total := by
    rw [magic]
    cases w : f.is64 <;> simp [w,startOf,hdrOf] at off <;>
      simp only [Write.glbHeader,w,off,hdrOf,Bool.false_eq_true,↓reduceIte,enc_eq] <;>
      repeat rw [extend _ _ _ _ (by simp [encLE_length] <;> decide)]
    all_goals rfl
  have sz := headerSize h
  cases hb : f.hasBin with
  | false =>
    obtain ⟨_,_,n⟩ := h.absent hb
    have fin : filled (Write.glbHeader f total) total = zeros f total := by
      simp [filled,zeros,hb,sz,show total-f.jsonOff = f.jsonLen by omega]
    rw [← fin]
    cases w : f.is64 <;> simp [headers,w,hdr32Bytes,hdr64Bytes,hb] <;>
      simpa [w,hdrOf] using pre
  | true =>
    obtain ⟨bo,n⟩ := h.present hb
    have size : (Write.glbHeader f total).length+f.jsonLen ≤ total := by omega
    rw [gap _ _ _ size] at pre
    cases w : f.is64 <;>
      simp only [headers,w,hdr32Bytes,hdr64Bytes,hb,Bool.false_eq_true,↓reduceIte] <;>
      simp only [w,hdrOf,Bool.false_eq_true,↓reduceIte] at pre bo <;>
      rw [pre,extend _ _ _ _ (by simp [sz]; omega),extend _ _ _ _ (by simp [sz,encodeLE_length]; omega)] <;>
      simp [zeros,hb,Write.binHeader,w,filled,sz,enc_eq,encLE_length,chunkTypeBIN,chunkBIN] <;>
      congr 2 <;> omega

theorem Layout.bounds (h : Layout f total j k) :
    total < 18446744073709551616 ∧ f.jsonOff+f.jsonLen ≤ total ∧ f.binOff+f.binLen ≤ total ∧
    (f.hasBin = true → f.binOff ≥ hdrOf f.is64) := by
  have := Nat.lt_of_le_of_lt h.limit (limit_lt_two64 _)
  cases hb : f.hasBin
  · obtain ⟨_,_,_⟩ := h.absent hb
    simp; omega
  · obtain ⟨_,_⟩ := h.present hb
    simp; omega

def headerCall := Stmt.call none 9 [.var 17,.var 11,.var 13]

theorem writeHeaders {l : Locals} {m : Mem} {a d : Nat} {tail : Block}
    (h : Layout f total j k) (hm : m d = some (List.replicate total 0))
    (hf : m a = some (frameBytes f tail)) (ne : d ≠ a)
    (hd : l 17 = some (.ptr d 0)) (ha : l 11 = some (.ptr a 0)) (ht : l 13 = some (.int IntTy.u64 total)) :
    ExS Gen.prog ⟨l,m,false⟩ headerCall .normal ⟨l,m.upd d (zeros f total),false⟩ := by
  obtain ⟨bound,jb,kb,bin⟩ := h.bounds
  have off := h.start
  have lim := h.limit
  let lc := frameLocals [0,1,2] [.ptr d 0,.ptr a 0,.int IntTy.u64 total]
  have args : EvArgs Gen.prog ⟨l,m,false⟩ [.var 17,.var 11,.var 13]
      [.ptr d 0,.ptr a 0,.int IntTy.u64 total] :=
    .cons (.var hd) (.cons (.var ha) (.cons (.var ht) .nil))
  rw [← headBytes h]
  cases w : f.is64
  · simp [w,limitOf,startOf,hdrOf] at lim off bin
    simp only [headers,w,Bool.false_eq_true,↓reduceIte]
    refine ExS.call (fn := Gen.tg3__glb_write_headers) args rfl rfl
      (write_headers32_writes lc m d a _ _ f total hm hf (frameView _ _) rfl rfl rfl
        ?_ ?_ w ?_ ?_ ?_ ?_ bin ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ne) (.inl rfl) <;> (try simp) <;> omega
  · simp [w,limitOf,startOf,hdrOf] at lim off bin
    simp only [headers,w,↓reduceIte]
    refine ExS.call (fn := Gen.tg3__glb_write_headers) args rfl rfl
      (write_headers64_writes lc m d a _ _ f total hm hf (frameView _ _) rfl rfl rfl
        ?_ bound w ?_ ?_ ?_ bin ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ne) (.inl rfl) <;> (try simp) <;> omega

end GlTF.C.Proofs.PublicWrite
