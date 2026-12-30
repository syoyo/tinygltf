import GlTF.C.Proofs.T7Typed

namespace GlTF.C.Proofs.Convert.Record
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def decorated (fs : Fields) (e : Write.Ext) (xs : Entries) :=
  emitted (fs ++ Write.extMembers e (fun _ => xs))

def before (fs : Fields) (e : Write.Ext) :=
  emitted fs ++ emitted [("extras",e.extras.map Write.dedup)] ++
    if e.exts = [] then emitted [("id",Write.oStr e.id)] else []

def after (e : Write.Ext) := if e.exts = [] then [] else emitted [("id",Write.oStr e.id)]

def OverlayRoom (xs : Entries) (name : String) :=
  24*(xs.length+1) < 18446744073709551616 ∧
  24*((members xs (str name)).length+1) < 18446744073709551616

variable {e : Write.Ext} {fs : Fields} {xs : Entries} {name k : String}

theorem decorated_eq (fs : Fields) (e : Write.Ext) (xs : Entries) :
    decorated fs e xs = before fs e ++
      (if e.exts = [] ∧ xs = [] then [] else [(extKey,Value.object xs)]) ++ after e := by
  by_cases ex : e.exts = [] <;> by_cases empty : xs = [] <;>
    cases he : e.extras <;> cases hd : Write.oStr e.id <;>
      simp [decorated,before,after,Write.extMembers,emitted,he,ex,empty,hd,extKey]

theorem before_ne (ne : extKey ∉ names fs) : extKey ∉ (before fs e).map Prod.fst := by
  have a : extKey ≠ str "extras" := by decide
  have b : extKey ≠ str "id" := by decide
  have hx : extKey ∉ (emitted [("extras",e.extras.map Write.dedup)]).map Prod.fst := by
    cases he : e.extras <;> simp [emitted,a]
  have hi : extKey ∉ (emitted [("id",Write.oStr e.id)]).map Prod.fst := by
    cases hd : Write.oStr e.id <;> simp [emitted,b]
  unfold before
  split <;> simp only [List.map_append,List.mem_append,absent ne,hx,hi,List.map_nil,List.not_mem_nil] <;> simp

theorem getBefore (pre post : Entries) (h : extKey ∉ pre.map Prod.fst) :
    get? (.object (pre ++ post)) extKey = get? (.object post) extKey := by
  induction pre with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    simp [get?,Ne.symm h.1]
    simpa [get?] using ih h.2

theorem setBefore (pre post : Entries) (w : Value) (h : extKey ∉ pre.map Prod.fst) :
    Write.setKey extKey w (pre ++ post) = pre ++ Write.setKey extKey w post := by
  induction pre with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    simp [Write.setKey,Ne.symm h.1,ih h.2]

theorem limitsOf (ne : extKey ∉ names fs) (size : fs.length ≤ 32) (room : OverlayRoom xs name) :
    Limits (decorated fs e xs) xs (str name) := by
  refine ⟨?_,?_,room.1,room.2⟩
  · rw [decorated_eq,List.append_assoc,getBefore _ _ (before_ne ne)]
    split
    · rename_i h
      exact .inr ⟨by simp [after,h.1,get?],h.2⟩
    · exact .inl (by simp [get?])
  · have len : (decorated fs e xs).length ≤ (fs ++ Write.extMembers e (fun _ => xs)).length :=
      List.length_filterMap_le _ _
    simp [Write.extMembers] at len
    omega

theorem putDecorated (ne : extKey ∉ names fs) (v : Value) :
    putExt (decorated fs e xs) xs (str name) (Write.setKey (str k) v (members xs (str name))) =
      decorated fs e (Write.setExt name k (some v) xs) := by
  have eq : members xs (str name) = Write.extEntries xs name := by
    unfold members Extension.child Write.extEntries
    cases get? (.object xs) (str name) with
    | none => rfl
    | some x => cases x <;> rfl
  unfold putExt
  rw [decorated_eq,decorated_eq,List.append_assoc,setBefore _ _ _ (before_ne ne),eq]
  simp only [Write.setExt,Write.setKey_ne_nil,and_false,↓reduceIte]
  split
  · rename_i h; simp [after,h.1,Write.setKey]
  · simp [Write.setKey]

end GlTF.C.Proofs.Convert.Record
