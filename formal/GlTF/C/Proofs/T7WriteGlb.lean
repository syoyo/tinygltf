import GlTF.C.Proofs.T7GlbInput

/-! The public GLB branch, including both widths, allocation failures
    and overflow. -/
namespace GlTF.C.Proofs.PublicWrite
open GlTF GlTF.C Convert Convert.Record
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

variable {orig m : Mem} {model err opt : Val} {js bin : Block}
  {depth p q pretty binary wd images buffers fuel : Nat} {wide : Bool}
  {fmt : Json.Binary64 → Block} {doc : Write.WModel}

structure BinarySettings (m : Mem) (depth : Nat) (opt : Val) (wide : Bool) : Prop where
  flag : ∃ a o blk, selected depth opt = .ptr a o ∧ m a = some blk ∧
    a < stackBlockBase ∧ Fld32 blk (o+8) (b2n wide)

theorem glbStep (input : BinInput orig model bin) (settings : BinarySettings orig depth opt wide)
    (active : binary ≠ 0) (ok : errArg err) (room : depth+5 ≤ 65536)
    (hj : js.length < 18446744073709551616) (hk : bin.length < 18446744073709551616) :
    OutputStep orig depth p q binary model err opt js (GlbResult p q (Write.glbBytes js bin wide)) := by
  intro y l tmp data st frame slots ht tk fresh dp dq h0 he hp hq ho h7 h9 ev
  let a := stackSlot (depth+3)
  let t := stackSlot (depth+4)
  let n := scratch y (depth+3)
  let lc := (((l.upd 11 (.ptr a 0)).upd 12 (.ptr t 0)).upd 15 .null).upd 16 (.int IntTy.u64 0)
  have ah : stackBlockBase ≤ a := (stackSlot_bounds (by omega)).1
  have th : stackBlockBase ≤ t := (stackSlot_bounds (by omega)).1
  have atne : a ≠ t := by simp [a,t,stackSlot]
  have na : n a = some (List.replicate 48 0) := by
    change ((y.upd a _).upd t _) a = _
    simp [atne]
  have nt : n t = some (List.replicate 8 0) := by simp [n,scratch,t]
  have ny : Reads y n := by
    intro i low _
    change ((y.upd a _).upd t _) i = _
    simp [show i ≠ a by omega,show i ≠ t by omega]
  have rd : Reads orig n := by
    intro i low live
    have e := frame i live (Nat.ne_of_lt (Nat.lt_of_lt_of_le low (stackSlot_bounds (by omega)).1))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le low (stackSlot_bounds (by omega)).1)) (lowMeta low)
    exact (ny i low (by rw [e]; exact live)).trans e
  obtain ⟨loc,bv,select,keep,v15,v16,src⟩ := selectResult (l := lc) input rd
    (by simp [lc,h0]) (by simp [lc]) (by simp [lc])
  obtain ⟨s,o,blk,ptr,hm,low,mode⟩ := settings.flag
  have opt' := (rd s low (by simp [hm])).trans hm
  have od : s ≠ tmp := by intro e; rw [e,fresh.2] at hm; contradiction
  have v4 : loc 4 = some (.ptr s o) := by rw [keep 4 (by decide) (by decide)]; simp [lc,ho,ptr]
  have v12 : loc 12 = some (.ptr t 0) := by rw [keep 12 (by decide) (by decide)]; simp [lc]
  have vars : PackVars loc p q tmp a js bin bv err := by
    refine ⟨?_,?_,?_,?_,?_,?_,v15,v16⟩ <;>
      rw [keep _ (by decide) (by decide)] <;> simp [lc,he,hp,hq,h7,h9]
  have slots' := slots.keep (ny p slots.low (by simp [slots.data])) (ny q slots.low' (by simp [slots.size]))
  have payload : Payload n p q tmp js bin bv :=
    ⟨slots',⟨data,(ny tmp fresh.1 (by simp [ht])).trans ht,tk⟩,fresh.1,dp,dq,src⟩
  obtain ⟨code,last,out,ex,post⟩ := layoutResult payload vars ok v12 na nt ah th
    (Nat.ne_of_lt (stackSlot_bounds (by omega)).2.2) atne hj hk v4 opt' (by omega) (by omega) od mode
  refine ⟨code,last,out,ExS.ite (bc := true) ev (by simp [truthy,active]) ?_,post⟩
  change ExS Gen.prog _ binaryOutput _ _
  rw [binary_eq]
  have st1 := st.push (by omega) (List.replicate 48 0)
  exact ExS.seq (st.exec (by omega) (by decide)) (ExS.seq (st1.exec (by omega) (by decide))
    (ExS.seq (ExS.set (.const _)) (ExS.seq (ExS.set (.cast (v := .int IntTy.u64 0) (.const _) rfl))
      (ExS.seq select (ExS.seq (clearTotal v12 nt) ex)))))

theorem write_glb (input : Input m depth fuel wd images buffers model err (.ptr p 0) (.ptr q 0) opt doc)
    (low : p < stackBlockBase) (low' : q < stackBlockBase) (ne : p ≠ q)
    (ps : ∃ blk, m p = some blk ∧ blk.length = 8) (qs : ∃ blk, m q = some blk ∧ blk.length = 8)
    (settings : Settings (initial m depth p q opt) depth opt pretty binary)
    (active : binary ≠ 0) (width : BinarySettings (initial m depth p q opt) depth opt wide)
    (src : BinInput (initial m depth p q opt) model (Write.firstData doc))
    (hk : (Write.firstData doc).length < 18446744073709551616)
    (print : Printable (initial m depth p q opt) (Write.toJson (wd != 0) (buffers != 0) doc) fmt pretty) :
    ∃ code out K, (∀ n, K ≤ n → callFunc Gen.prog n 368 [model,err,.ptr p 0,.ptr q 0,opt] m =
      .ok (some (.int IntTy.u32 code),out)) ∧
      (GlbResult p q (Write.glbBytes (text fmt pretty (Write.toJson (wd != 0) (buffers != 0) doc))
        (Write.firstData doc) wide) code out ∨ (code = 81 ∧ Outputs out p q)) ∧
      (code = 81 → valNonfinite (Write.toJson (wd != 0) (buffers != 0) doc) = true) ∧
      (code = 0 → valNonfinite (Write.toJson (wd != 0) (buffers != 0) doc) = false) := by
  obtain ⟨slots,cap⟩ := initialSlots low low' ne ps qs depth opt
  have room := input.room
  have size := print.size
  have step := glbStep (p := p) (q := q) (js := text fmt pretty (Write.toJson (wd != 0) (buffers != 0) doc))
    src width active input.errors (by omega) (by omega) hk
  obtain ⟨code,out,K,run,h⟩ := write input (renderFinish slots input.errors cap (by omega) settings print
    (fun _ h => .inl ⟨.inl rfl,h⟩) step)
  refine ⟨code,out,K,run,?_⟩
  rcases h with ⟨fail, imp⟩ | ⟨post, nfFalse⟩
  · have hb : stackBlockBase ≤ stackSlot (depth+1) := (stackSlot_bounds (by omega)).1
    have reset := slots.preserve fail.2.1 hb hb
    refine ⟨fail.1.elim (fun e => .inl (.inl ⟨.inl e,reset⟩)) (fun e => .inr ⟨e,reset⟩),imp,?_⟩
    intro h0
    rcases fail.1 with h50 | h81 <;> omega
  · refine ⟨.inl post,?_ ,fun _ => nfFalse⟩
    intro h81
    rcases post with ⟨hleft,_⟩ | ⟨h0,_⟩
    · rcases hleft with h50 | h80
      · omega
      · omega
    · omega

end GlTF.C.Proofs.PublicWrite
