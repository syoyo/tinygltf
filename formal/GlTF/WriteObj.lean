/-
  Reading the tree that the writer makes for one object gives the object.

  All statements are about `canon fmt (w x)`: the tree after its text was
  parsed. What a reader does with a member depends only on `get?`, so each
  proof looks up the members in the list that `mk` was given.
-/
import GlTF.WriteText

namespace GlTF.Write
open GlTF GlTF.Json GlTF.FromJson

/-! ### Looking up members -/

theorem canonList_eq (fmt : Binary64 → GlTF.Bytes) : ∀ vs, canonList fmt vs = vs.map (canon fmt)
  | [] => rfl
  | v :: vs => by rw [canonList, canonList_eq fmt vs]; rfl

theorem canonEntries_eq (fmt : Binary64 → GlTF.Bytes) : ∀ es, canonEntries fmt es = es.map fun e => (e.1, canon fmt e.2)
  | [] => rfl
  | (k, v) :: es => by rw [canonEntries, canonEntries_eq fmt es]; rfl

theorem get?_entries (fmt : Binary64 → GlTF.Bytes) (k : GlTF.Bytes) : ∀ es : Entries,
    get? (.object (canonEntries fmt es)) k = (get? (.object es) k).map (canon fmt)
  | [] => rfl
  | (k', v) :: es => by
    have ih := get?_entries fmt k es
    simp only [get?, canonEntries, List.find?_cons] at ih ⊢
    by_cases h : (k' == k) = true
    · simp [h]
    · simp only [Bool.not_eq_true] at h; simp only [h]; exact ih

theorem get?_canon (fmt : Binary64 → GlTF.Bytes) (v : Value) (k : GlTF.Bytes) (h : ∀ x, v ≠ .real x) :
    get? (canon fmt v) k = (get? v k).map (canon fmt) := by
  cases v with
  | object es => simp only [canon]; exact get?_entries fmt k es
  | real x => exact absurd rfl (h x)
  | _ => simp [canon, get?]

theorem get?_canon_mk (fmt : Binary64 → GlTF.Bytes) (ms : List (String × Option Value)) (k : GlTF.Bytes) :
    get? (canon fmt (mk ms)) k = (get? (mk ms) k).map (canon fmt) :=
  get?_canon fmt _ k (by intro x h; simp [mk] at h)

theorem get?_nil (k : GlTF.Bytes) : get? (mk []) k = none := rfl

theorem get?_same (k : String) (o : Option Value) (ms : List (String × Option Value)) :
    get? (mk ((k, o) :: ms)) (str k) = o.or (get? (mk ms) (str k)) := by
  cases o <;> simp [mk, get?]

theorem get?_ne {k' k : String} (h : str k' ≠ str k) (o : Option Value) (ms : List (String × Option Value)) :
    get? (mk ((k', o) :: ms)) (str k) = get? (mk ms) (str k) := by
  cases o
  · simp [mk, get?]
  · have : (str k' == str k) = false := by simpa using h
    simp [mk, get?, this]

theorem finiteEntries_eq : ∀ es, finiteEntries es = es.all fun e => finite e.2
  | [] => rfl
  | (k, v) :: es => by rw [finiteEntries, finiteEntries_eq es]; rfl

theorem finiteList_eq : ∀ vs, finiteList vs = vs.all finite
  | [] => rfl
  | v :: vs => by rw [finiteList, finiteList_eq vs]; rfl

theorem finite_mk (ms : List (String × Option Value)) : finite (mk ms) = ms.all fun m => m.2.all finite := by
  simp only [mk, finite, finiteEntries_eq]
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨k, o⟩ := m
    cases o <;> simp_all

/-! ### Reading one member -/

section
variable (fmt : Binary64 → GlTF.Bytes)

def rMemb {α : Type} (conv : Value → Option α) (x : Option Value) (required : Bool) (d : α) : Option α :=
  match x with
  | none => if required then none else some d
  | some v => conv v

theorem memb_eq {α : Type} (conv : Value → Option α) (o : Value) (key : String) (r : Bool) (d : α) :
    memb conv o key r d = rMemb conv (get? o (str key)) r d := by
  unfold memb field rMemb
  cases get? o (str key) with
  | none => cases r <;> rfl
  | some v => simp only; cases conv v <;> rfl

def cInt (v : Value) : Option Int32 := (toInt32? v).map Int32.ofInt
def cU64 (v : Value) : Option UInt64 := (toUInt64? v).map Nat.toUInt64
def cNum (v : Value) : Option F64 := (toDouble? v).map f64
def cBool (v : Value) : Option Int32 := (toBool? v).map fun b => if b then 1 else 0
def cInts (v : Value) : Option (List Int32) := (toInt32s? v).map (List.map Int32.ofInt)
def cNums (v : Value) : Option (List F64) := (toDoubles? v).map (List.map f64)

theorem int_eq (o key d r) : int o key d r = rMemb cInt (get? o (str key)) r d := memb_eq ..
theorem uint64_eq (o key r) : uint64 o key r = rMemb cU64 (get? o (str key)) r 0 := memb_eq ..
theorem double_eq (o key d r) : double o key d r = rMemb cNum (get? o (str key)) r d := memb_eq ..
theorem bool_eq (o key) : bool o key = rMemb cBool (get? o (str key)) false 0 := memb_eq ..
theorem string_eq (o key r) : string o key r = rMemb toString? (get? o (str key)) r [] := memb_eq ..
theorem ints_eq (o key r) : ints o key r = rMemb cInts (get? o (str key)) r [] := memb_eq ..
theorem doubles_eq (o key) : doubles o key = rMemb cNums (get? o (str key)) false [] := memb_eq ..

def rObj : Option Value → Option Value
  | some (.object es) => some (.object es)
  | _ => none
theorem obj_eq (o key) : obj? o key = rObj (get? o (str key)) := rfl
def rArr : Option Value → List Value
  | some (.array vs) => vs
  | _ => []
theorem arr_eq (o key) : arr o key = rArr (get? o (str key)) := rfl
def rFixed (x : Option Value) (d : List F64) : List F64 :=
  let xs := (match x with | some (.array vs) => (vs.take d.length).map toDouble | _ => []).map f64
  xs ++ d.drop xs.length
theorem fixed_eq (o key d) : fixed o key d = rFixed (get? o (str key)) d := rfl

/-! ### Integers, strings and flags -/

theorem canon_i32 (n : Int32) : canon fmt (i32 n) = i32 n := rfl
theorem canon_u64 (n : UInt64) : canon fmt (u64 n) = u64 n := rfl
theorem canon_string (s : GlTF.Bytes) : canon fmt (.string s) = .string s := rfl

theorem cInt_i32 (n : Int32) : cInt (i32 n) = some n := by
  have h1 := n.toInt_lt; have h2 := n.le_toInt
  simp only [cInt, i32, toInt32?, intValue?]
  rw [Option.filter_some, if_pos (by simp only [decide_eq_true_eq]; omega)]
  simp

theorem r_i32 (n : Int32) (r d) : rMemb cInt (some (i32 n)) r d = some n := cInt_i32 n

theorem r_dInt (n d : Int32) (wd) : rMemb cInt ((dInt n d wd).map (canon fmt)) false d = some n := by
  unfold dInt
  split
  · rename_i h; simp [rMemb, h.1]
  · exact cInt_i32 n

theorem r_oIdx (n : Int32) (h : -1 ≤ n.toInt) : rMemb cInt ((oIdx n).map (canon fmt)) false (-1) = some n := by
  unfold oIdx
  split
  · have : n = -1 := Int32.toInt_inj.mp (by rw [show (-1 : Int32).toInt = -1 from rfl]; omega)
    simp [rMemb, this]
  · exact cInt_i32 n

theorem cU64_u64 (n : UInt64) (h : n.toNat < 2 ^ 63) : cU64 (u64 n) = some n := by
  have e : n.toInt64.toInt = n.toNat := by
    rw [← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64, BitVec.toInt_eq_toNat_of_lt (by simpa using by omega)]; rfl
  simp only [cU64, u64, toUInt64?, intValue?, e]
  rw [Option.filter_some, if_pos (by simp only [decide_eq_true_eq]; omega)]
  simp

theorem r_u64 (n : UInt64) (h : n.toNat < 2 ^ 63) (r d) : rMemb cU64 (some (u64 n)) r d = some n := cU64_u64 n h

theorem r_dU64 (n : UInt64) (h : n.toNat < 2 ^ 63) (wd) :
    rMemb cU64 ((dU64 n wd).map (canon fmt)) false 0 = some n := by
  unfold dU64
  split
  · rename_i h; simp [rMemb, h.1]
  · exact cU64_u64 n h

theorem r_oStr (s : GlTF.Bytes) : rMemb toString? ((oStr s).map (canon fmt)) false [] = some s := by
  unfold oStr
  split
  · rename_i h; simp [rMemb, h]
  · rfl

theorem r_string (s : GlTF.Bytes) (r d) : rMemb toString? (some (.string s)) r d = some s := rfl

theorem r_dBool (n : Int32) (h : n = 0 ∨ n = 1) (wd) :
    rMemb cBool ((dBool n wd).map (canon fmt)) false 0 = some n := by
  rcases h with rfl | rfl <;> cases wd <;> rfl

theorem mapM_some {α β γ : Type} (f : β → Option γ) (g : α → β) (h : α → γ) :
    ∀ l : List α, (∀ x ∈ l, f (g x) = some (h x)) → (l.map g).mapM f = some (l.map h)
  | [], _ => rfl
  | x :: l, hl => by
    rw [List.map_cons, List.mapM_cons, hl x (by simp), mapM_some f g h l (fun y hy => hl y (by simp [hy]))]; rfl

theorem r_ints_list (l : List Int32) (r d) :
    rMemb cInts (some (canon fmt (.array (l.map i32)))) r d = some l := by
  have e : canon fmt (.array (l.map i32)) = .array (l.map i32) := by
    simp [canon, canonList_eq, Function.comp_def, canon_i32]
  have : (l.map i32).mapM toInt32? = some (l.map Int32.toInt) := by
    refine mapM_some _ _ _ l fun x _ => ?_
    have h1 := x.toInt_lt; have h2 := x.le_toInt
    simp only [i32, toInt32?, intValue?]
    rw [Option.filter_some, if_pos (by simp only [decide_eq_true_eq]; omega)]
  rw [e]
  simp [rMemb, cInts, toInt32s?, this, Function.comp_def]

theorem r_oInts (l : List Int32) : rMemb cInts ((oInts l).map (canon fmt)) false [] = some l := by
  unfold oInts oList
  split
  · rename_i h; simp [rMemb, h]
  · exact r_ints_list fmt l _ _

/-! ### Doubles -/

theorem f64_ofBits (x : F64) : f64 (Binary64.ofBits x.bits.toNat) = x := by
  have h := x.bits.toNat_lt
  have : (Binary64.ofBits x.bits.toNat).toBits = x.bits.toNat := by
    simp only [Binary64.ofBits, Binary64.toBits]
    by_cases hs : x.bits.toNat / 2 ^ 63 % 2 = 1
    · simp only [hs, decide_true, if_true]; omega
    · simp only [hs, decide_false]; simp; omega
  simp [f64, this]

variable (hfmt : ∀ x : Binary64, x.Finite → FmtOk (fmt x) x)
include hfmt

theorem toDouble_num (x : F64) (h : finite (num x) = true) :
    toDouble? (canon fmt (num x)) = some (Binary64.ofBits x.bits.toNat) := by
  have hx : (Binary64.ofBits x.bits.toNat).Finite :=
    ⟨by simpa [num, finite] using h, Nat.mod_lt _ (by decide)⟩
  obtain ⟨n, v, h1, h2, h3⟩ := hfmt _ hx
  simp only [num, canon, reread_eq h1 h2, h3]

theorem r_num (x : F64) (h : finite (num x) = true) (r d) :
    rMemb cNum (some (canon fmt (num x))) r d = some x := by
  simp [rMemb, cNum, toDouble_num fmt hfmt x h, f64_ofBits]

theorem r_dNum (x d : F64) (wd) (hd : F64.eq x d = true → x = d) (h : (dNum x d wd).all finite = true) :
    rMemb cNum ((dNum x d wd).map (canon fmt)) false d = some x := by
  unfold dNum at h ⊢
  split
  · rename_i hc; simp [rMemb, hd hc.1]
  · rename_i hc; rw [if_neg hc] at h; exact r_num fmt hfmt x h _ _

theorem r_positive (x : F64) (hd : F64.lt F64.zero x = false → x = F64.zero) (h : (positive x).all finite = true) :
    rMemb cNum ((positive x).map (canon fmt)) false F64.zero = some x := by
  unfold positive at h ⊢
  split
  · rename_i hc; rw [if_pos hc] at h; exact r_num fmt hfmt x h _ _
  · rename_i hc; simp [rMemb, hd (by simpa using hc)]

theorem r_oNums (l : List F64) (h : (oNums l).all finite = true) :
    rMemb cNums ((oNums l).map (canon fmt)) false [] = some l := by
  unfold oNums oList at h ⊢
  split
  · rename_i h; simp [rMemb, h]
  · rename_i hn
    rw [if_neg hn] at h
    simp only [Option.all_some, finite, finiteList_eq, List.all_map, List.all_eq_true, Function.comp] at h
    have : (l.map (canon fmt ∘ num)).mapM toDouble? = some (l.map fun x => Binary64.ofBits x.bits.toNat) :=
      mapM_some _ _ _ l fun x hx => toDouble_num fmt hfmt x (h x hx)
    simp only [Option.map_some, rMemb, cNums, canon, canonList_eq, toDoubles?, List.map_map, this]
    simp [Function.comp_def, f64_ofBits]

omit hfmt in
theorem toDouble_of? {v : Value} {x : Binary64} (h : toDouble? v = some x) : toDouble v = x := by
  cases v <;> simp [toDouble?] at h
  · exact h
  · exact h

theorem r_nums (l d : List F64) (hl : l.length = d.length) (h : finite (.array (l.map num)) = true) :
    rFixed (some (canon fmt (.array (l.map num)))) d = l := by
  simp only [finite, finiteList_eq, List.all_map, List.all_eq_true, Function.comp] at h
  have e : (l.map (canon fmt ∘ num)).map toDouble = l.map fun x => Binary64.ofBits x.bits.toNat := by
    rw [List.map_map]
    exact List.map_congr_left fun x hx => toDouble_of? (toDouble_num fmt hfmt x (h x hx))
  have t : (l.map (canon fmt ∘ num)).take d.length = l.map (canon fmt ∘ num) := List.take_of_length_le (by simp [hl])
  simp only [rFixed, canon, canonList_eq, List.map_map, t, e]
  simp [Function.comp_def, f64_ofBits, hl]

/-- A fixed-size array and its default. -/
def FixedOk (l d : List F64) : Prop :=
  l.length = d.length ∧ ((l.zip d).all (fun p => F64.eq p.1 p.2) = true → l = d)

theorem r_dNums (l d : List F64) (wd) (h1 : FixedOk l d) (h2 : d ≠ []) (h : (dNums l d wd).all finite = true) :
    rFixed ((dNums l d wd).map (canon fmt)) d = l := by
  have hn : l ≠ [] := by
    intro h0; apply h2; have := h1.1; rw [h0] at this; exact List.eq_nil_of_length_eq_zero this.symm
  unfold dNums oNums oList at h ⊢
  split
  · rename_i hc; simp [rFixed, h1.2 hc.1]
  · rename_i hc; rw [if_neg hc, if_neg hn] at h; exact r_nums fmt hfmt l d h1.1 h

end

/-! ### Objects and arrays as members -/

section
variable (fmt : Binary64 → GlTF.Bytes)

theorem r_obj (ms) : rObj (some (canon fmt (mk ms))) = some (canon fmt (mk ms)) := rfl

theorem r_arr {α : Type} (w : α → Value) (l : List α) :
    rArr ((oList w l).map (canon fmt)) = l.map fun x => canon fmt (w x) := by
  unfold oList
  split
  · rename_i h; simp [rArr, h]
  · simp [rArr, canon, canonList_eq, Function.comp_def]

theorem finite_oList {α : Type} {w : α → Value} {l : List α} (h : (oList w l).all finite = true) :
    ∀ x ∈ l, finite (w x) = true := by
  unfold oList at h
  split at h
  · rename_i h0; simp [h0]
  · simpa [finite, finiteList_eq] using h

theorem mapM_idx {β γ : Type} (f : β × Nat → Option γ) (g : β → Nat → γ) :
    ∀ (l : List β) (k : Nat), (∀ i x, l[i]? = some x → f (x, k + i) = some (g x (k + i))) →
      (l.zipIdx k).mapM f = some ((l.zipIdx k).map fun p => g p.1 p.2)
  | [], _, _ => rfl
  | x :: l, k, h => by
    have h0 := h 0 x rfl
    have ih := mapM_idx f g l (k + 1) fun i y hy => by
      have := h (i + 1) y (by simpa using hy)
      rwa [show k + (i + 1) = k + 1 + i by omega] at this
    simp only [Nat.add_zero] at h0
    rw [List.zipIdx_cons, List.mapM_cons, h0, ih]; rfl

/-- A section of the document. -/
theorem sectionIdx_ok {α β : Type} (f : Nat → Value → Option β) (w : α → Value) (n : α → Nat → β)
    (l : List α) (o : Value) (key : String) (hk : get? o (str key) = (oList w l).map (canon fmt))
    (ho : ∀ x, ∃ ms, w x = mk ms)
    (h : ∀ i x, l[i]? = some x → f i (canon fmt (w x)) = some (n x i)) :
    sectionIdx f o key = some (l.zipIdx.map fun p => n p.1 p.2) := by
  have e : ∀ (l : List α) k, (l.map fun x => canon fmt (w x)).zipIdx k = (l.zipIdx k).map fun p => (canon fmt (w p.1), p.2) := by
    intro l; induction l with
    | nil => intro k; rfl
    | cons x l ih => intro k; simp [ih]
  unfold sectionIdx
  rw [arr_eq, hk, r_arr, e]
  rw [List.mapM_map]
  refine mapM_idx _ n l 0 fun i x hx => ?_
  obtain ⟨ms, hm⟩ := ho x
  have := h i x hx
  simp only [Nat.zero_add, Function.comp]
  rw [hm] at this ⊢
  exact this

theorem section_ok {α β : Type} (f : Value → Option β) (w : α → Value) (n : α → β)
    (l : List α) (o : Value) (key : String) (hk : get? o (str key) = (oList w l).map (canon fmt))
    (ho : ∀ x, ∃ ms, w x = mk ms) (h : ∀ x ∈ l, f (canon fmt (w x)) = some (n x)) :
    section' f o key = some (l.map n) := by
  have := sectionIdx_ok fmt (fun _ => f) w (fun x _ => n x) l o key hk ho
    (fun i x hx => h x (List.mem_of_getElem? hx))
  rw [section', this]
  congr 1
  rw [show (fun p : α × Nat => n p.1) = n ∘ Prod.fst from rfl, ← List.map_map, List.zipIdx_map_fst]

/-! ### Extras and extensions -/

theorem get?_append (a b : List (String × Option Value)) (k : GlTF.Bytes) :
    get? (mk (a ++ b)) k = (get? (mk a) k).or (get? (mk b) k) := by
  simp only [mk, get?, List.filterMap_append, List.find?_append]
  cases List.find? _ (List.filterMap _ a) <;> simp

/-- What is read back: the extensions with what `f` added, and numbers as their
    text reads. -/
def nExt (e : Ext) (f : Entries → Entries := id) : Ext :=
  { extras := e.extras.map fun v => canon fmt (dedup v), exts := canonEntries fmt (f (rawExts e)), id := e.id }

def extOpt (e : Ext) (f : Entries → Entries) : Option Value :=
  (if e.exts = [] then none else some (.object (f (rawExts e)))).or
    (if e.exts = [] ∧ f (rawExts e) ≠ [] then some (.object (f (rawExts e))) else none)

theorem get?_ext_extras (e f) : get? (mk (extMembers e f)) (str "extras") = e.extras.map dedup := by
  simp only [extMembers]
  rw [get?_same, get?_ne (by decide), get?_ne (by decide), get?_ne (by decide), get?_nil, Option.or_none]
theorem get?_ext_exts (e f) : get? (mk (extMembers e f)) (str "extensions") = extOpt e f := by
  simp only [extMembers]
  rw [get?_ne (by decide), get?_same, get?_ne (by decide), get?_same, get?_nil, Option.or_none]; rfl
theorem get?_ext_id (e f) : get? (mk (extMembers e f)) (str "id") = oStr e.id := by
  simp only [extMembers]
  rw [get?_ne (by decide), get?_ne (by decide), get?_same, get?_ne (by decide), get?_nil, Option.or_none]
theorem get?_ext_ne {k : String} (h : str "extras" ≠ str k ∧ str "extensions" ≠ str k ∧ str "id" ≠ str k) (e f) :
    get? (mk (extMembers e f)) (str k) = none := by
  simp only [extMembers]
  rw [get?_ne h.1, get?_ne h.2.1, get?_ne h.2.2, get?_ne h.2.1, get?_nil]

theorem readEntries_canon (o : Value) (e : Ext) (f : Entries → Entries)
    (h : get? o (str "extensions") = (extOpt e f).map (canon fmt)) :
    readEntries o "extensions" = canonEntries fmt (f (rawExts e)) := by
  unfold readEntries
  rw [h]
  unfold extOpt
  by_cases h1 : e.exts = []
  · by_cases h2 : f (rawExts e) = []
    · simp [h1, h2, canonEntries]
    · simp [h1, h2, canon]
  · simp [h1, canon]

theorem readExt_canon (o : Value) (e : Ext) (f : Entries → Entries)
    (h1 : get? o (str "extras") = (e.extras.map dedup).map (canon fmt))
    (h2 : get? o (str "extensions") = (extOpt e f).map (canon fmt))
    (h3 : get? o (str "id") = (oStr e.id).map (canon fmt)) : readExt o = nExt fmt e f := by
  unfold readExt nExt
  rw [readEntries_canon fmt o e f h2, h1, h3]
  congr 1
  · simp [Function.comp_def]
  · unfold oStr; split
    · rename_i h; simp [h]
    · simp [canon, toString?]

/-- Extensions are read through the entries. -/
theorem ext?_eq (o : Value) (name : String) :
    ext? o name = obj? (.object (readEntries o "extensions")) name := by
  unfold ext? readEntries
  rw [obj_eq]
  cases get? o (str "extensions") with
  | none => rfl
  | some v => cases v <;> rfl

theorem get?_setKey_same (k : GlTF.Bytes) (v : Value) : ∀ es : Entries, get? (.object (setKey k v es)) k = some v
  | [] => by simp [setKey, get?]
  | e :: es => by
    unfold setKey
    split
    · simp [get?]
    · rename_i h
      have ih := get?_setKey_same k v es
      simp only [get?] at ih ⊢
      rw [List.find?_cons_of_neg (by simpa using h)]; exact ih

theorem get?_setKey_ne {k k' : GlTF.Bytes} (h : k' ≠ k) (v : Value) : ∀ es : Entries,
    get? (.object (setKey k' v es)) k = get? (.object es) k
  | [] => by simp [setKey, get?, h]
  | e :: es => by
    unfold setKey
    split
    · rename_i he
      simp only [get?]
      rw [List.find?_cons_of_neg (by simpa using h), List.find?_cons_of_neg (by simpa [he] using h)]
    · have ih := get?_setKey_ne h v es
      simp only [get?] at ih ⊢
      by_cases hc : (e.1 == k) = true
      · simp only [List.find?_cons, hc]
      · simp only [Bool.not_eq_true] at hc
        simp only [List.find?_cons, hc]; exact ih

theorem setKey_ne_nil (k v) : ∀ es, setKey k v es ≠ []
  | [] => by simp [setKey]
  | e :: es => by unfold setKey; split <;> simp

/-- The extension `name` among the entries that are read back. -/
def extIn (es : Entries) (name : String) : Option Value := obj? (.object (canonEntries fmt es)) name

theorem extIn_set_ne {name name' key : String} (h : str name' ≠ str name) (v : Option Value) (es : Entries) :
    extIn fmt (setExt name' key v es) name = extIn fmt es name := by
  cases v with
  | none => rfl
  | some v => simp only [extIn, obj_eq, get?_entries, setExt, get?_setKey_ne h]

/-- A value that was set is read back. -/
theorem extIn_set {α : Type} (name key : String) (v : Value) (es : Entries) (d : α) (g : Value → Option α)
    (conv : Option Value → Option α) (hg : ∀ o, g o = conv (get? o (str key))) :
    ifObj (extIn fmt (setExt name key (some v) es) name) d g = conv (some (canon fmt v)) := by
  simp only [extIn, obj_eq, get?_entries, setExt, get?_setKey_same, Option.map_some, canon, rObj, ifObj, hg]

end

end GlTF.Write
