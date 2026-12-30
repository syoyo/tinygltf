import GlTF.C.Gen
import GlTF.C.Proofs.T7DtoaToken

/-! Per-input validation of the translated formatter. No external decimal
    table is present in the initial memory. -/
namespace GlTF.C.Proofs.Dtoa
open GlTF.C GlTF.Json

def memory : Mem := fun b => if b = 1 then some (List.replicate 64 0) else none

def run (fuel bits : Nat) : Option Block :=
  match callFunc Gen.prog fuel Gen.fid_tg3json__dtoa_c [.f64 bits,.ptr 1 0] memory with
  | .ok (some (.ptr 1 n), out) =>
    let token := ((out 1).getD []).take n
    if 0 < n ∧ n < 64 ∧ token.length = n ∧ 0 ∉ token then some token else none
  | _ => none

theorem run_sound {fuel bits : Nat} {t : Block} (ok : run fuel bits = some t) :
    ∃ m buf, callFunc Gen.prog fuel 372 [.f64 bits,.ptr 1 0] memory =
      .ok (some (.ptr 1 t.length),m) ∧ m 1 = some buf ∧ buf.take t.length = t ∧
      0 < t.length ∧ t.length < 64 ∧ 0 ∉ t := by
  unfold run at ok
  split at ok
  · rename_i n m ex
    dsimp only at ok
    split at ok
    · rename_i good
      obtain ⟨pos,small,len,nz⟩ := good
      cases ok
      cases hm : m 1 with
      | none => simp [hm] at len; omega
      | some buf =>
        rw [hm] at len nz
        refine ⟨m,buf,?_,hm,?_,?_,?_,nz⟩
        · rw [len]; exact ex
        · rw [len]; rfl
        · rw [len]; exact pos
        · rw [len]; exact small
    · contradiction
  · contradiction

/-- Executable form of the serializer's nonfinite-token substitution.
    T7DtoaTable proves it agrees with the serializer proof. -/
def renderToken (t : Block) : Block :=
  let byte := fun i : Nat => match t[i]? with | some b => b.toNat | none => 0
  let c := if byte 0 = 45 then byte 1 else byte 0
  if decide (c = 110) || decide (c = 78) || decide (c = 105) || decide (c = 73)
  then [110,117,108,108] else t

variable (render : Block → Block)

def validate (fuel bits : Nat) (t : Block) : Bool :=
  let x := Binary64.ofBits bits
  run fuel bits == some t && (decide (x.exp = 2047) || Write.checkToken (render t) x)

theorem validate_sound {fuel bits : Nat} {t : Block} (ok : validate render fuel bits t = true) :
    run fuel bits = some t ∧
      ((Binary64.ofBits bits).Finite → Write.FmtOk (render t) (Binary64.ofBits bits)) := by
  simp only [validate,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq,
    Write.checkToken_iff] at ok
  refine ⟨ok.1,fun h => ok.2.resolve_left ?_⟩
  exact Nat.ne_of_lt h.1

/-- Check every encoded record, including records shadowed by duplicates. -/
def tableOK (fuel : Nat) (blk : Block) : Bool :=
  if h : blk.length < 9 then blk.isEmpty
  else
    let bits := decodeLE (blk.take 8)
    let n := (blk[8]'(by omega)).toNat
    if n < 64 ∧ 9 + n ≤ blk.length then
      validate render fuel bits ((blk.drop 9).take n) && tableOK fuel (blk.drop (9+n))
    else false
termination_by blk.length
decreasing_by simp; omega

theorem lookup {fuel bits : Nat} {t : Block} (blk : Block)
    (ok : tableOK render fuel blk = true) (found : dtoaFind blk bits = some t) :
    validate render fuel bits t = true := by
  rw [tableOK] at ok
  rw [dtoaFind] at found
  split at ok
  · rename_i h; simp [h] at found
  rename_i h
  simp only [h,↓reduceDIte] at found
  dsimp only at ok
  split at ok
  · rename_i size
    rw [dite_eq_left size] at found
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    split at found
    · rename_i eq
      cases found
      rw [← eq]; exact first
    · exact lookup _ rest found
  · contradiction
termination_by blk.length
decreasing_by simp; omega

end GlTF.C.Proofs.Dtoa
