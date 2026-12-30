import GlTF.C.Proofs.T7DtoaValid
import GlTF.C.Proofs.T4F32

namespace GlTF.C.Proofs.Dtoa
open GlTF.C GlTF.Json GlTF.Write DtoaDigits
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

variable {bits ob oo depth : Nat} {m : Mem} {blk : Block}

def nonfiniteToken (bits : Nat) : Block :=
  if bits % 2^52 ≠ 0 then [110,97,110]
  else if bits < 2^63 then [105,110,102] else [45,105,110,102]

theorem nonfinite_dispatch (top : (Binary64.ofBits bits).exp = 2047) :
    specialToken bits = nonfiniteToken bits := by
  change bits / 2^52 % 2048 = 2047 at top
  have mask : bits &&& 0x7ff0000000000000 = 0x7ff0000000000000 := by
    have hi : (bits &&& 0x7ff0000000000000) / 2^52 = 2047 := by
      rw [← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow,
        show (0x7ff0000000000000 : Nat) >>> 52 = 2^11-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
      exact top
    have lo : (bits &&& 0x7ff0000000000000) % 2^52 = 0 := by
      rw [← Nat.and_two_pow_sub_one_eq_mod,Nat.and_assoc,
        show (0x7ff0000000000000 : Nat) &&& (2^52-1) = 0 from rfl,Nat.and_zero]
    omega
  have mag : bits &&& 0x7fffffffffffffff = bits % 2^63 := Nat.and_two_pow_sub_one_eq_mod _ 63
  have man : bits &&& 0xfffffffffffff = bits % 2^52 := Nat.and_two_pow_sub_one_eq_mod _ 52
  by_cases nz : bits % 2^52 ≠ 0
  · simp [specialToken,nonfiniteToken,isNanBits,mask,man,nz]
  · have inf : bits % 2^63 = 0x7ff0000000000000 := by omega
    simp [specialToken,nonfiniteToken,isNanBits,isInfBits,mask,man,nz,mag,inf]

structure Token (bits : Nat) (t : Block) : Prop where
  pos : 0 < t.length
  clean : 0 ∉ t
  finite : (Binary64.ofBits bits).Finite → FmtOk t (Binary64.ofBits bits) ∧ renderToken t = t
  special : (Binary64.ofBits bits).exp = 2047 →
    t = nonfiniteToken bits ∧ renderToken t = [110,117,108,108]

private theorem special_ok (top : (Binary64.ofBits bits).exp = 2047) :
    Token bits (specialToken bits) := by
  rw [nonfinite_dispatch top]
  refine ⟨?_,?_,fun fin => False.elim ((Nat.ne_of_lt fin.1) top),fun _ => ⟨rfl,?_⟩⟩
  all_goals unfold nonfiniteToken; split <;> first | decide | split <;> decide

/-- The canonical token for a 64-bit binary64 payload: the pure formatter
    result for finite values, and the non-finite spelling otherwise. -/
noncomputable def bitsToken (bits : Nat) : Block := by
  classical
  exact if hb : bits < 2^64 then
    if fin : (Binary64.ofBits bits).Finite then finiteTokenAll bits fin
    else nonfiniteToken bits
  else [48]

theorem bitsToken_of_finite (hb : bits < 2^64)
    (fin : (Binary64.ofBits bits).Finite) :
    bitsToken bits = finiteTokenAll bits fin := by
  classical
  simp [bitsToken, hb, fin]

theorem bitsToken_nonfinite (hb : bits < 2^64)
    (top : (Binary64.ofBits bits).exp = 2047) :
    bitsToken bits = specialToken bits := by
  classical
  have nf : ¬ (Binary64.ofBits bits).Finite := by
    simp only [Binary64.Finite, Binary64.ofBits] at top ⊢
    omega
  simp [bitsToken, hb, nf, nonfinite_dispatch top]

/-- Total correctness for every 64-bit payload. The stack-restored
    postcondition describes the only caller-visible write. -/
theorem call_correct (hb : bits < 2^64) (dest : m ob = some blk) (room : oo+64 ≤ blk.length)
    (stack : StackPrefix m depth) (slots : depth+5 ≤ 65536) :
    ∃ mem extra K, Token bits (bitsToken bits) ∧
      (bitsToken bits).length + extra.length ≤ 49 ∧
      mem ob = some (splice blk oo (bitsToken bits ++ extra)) ∧
      restoreStack m mem = m.upd ob (splice blk oo (bitsToken bits ++ extra)) ∧
      ∀ n, K ≤ n → callFunc Gen.prog n 372 [.f64 bits,.ptr ob oo] m =
        .ok (some (.ptr ob (oo+(bitsToken bits).length)),mem) := by
  let l := frameLocals [0,1] [.f64 bits,.ptr ob oo]
  have exec : ∃ lc mem extra, Token bits (bitsToken bits) ∧
      (bitsToken bits).length + extra.length ≤ 49 ∧
      ExS Gen.prog ⟨l,m,false⟩ Gen.tg3json__dtoa_c.body
        (.ret (some (.ptr ob (oo+(bitsToken bits).length)))) ⟨lc,mem,false⟩ ∧
      mem ob = some (splice blk oo (bitsToken bits ++ extra)) ∧
      ∀ i, i ≠ ob → Caller m i → mem i = m i := by
    by_cases top : (Binary64.ofBits bits).exp = 2047
    · have hts : bitsToken bits = specialToken bits := bitsToken_nonfinite hb top
      rw [hts]
      obtain ⟨l1,a,dec⟩ := decode_exec (l := l) (m := m) (ob := ob) (oo := oo) rfl rfl hb
      obtain ⟨l2,m2,b,db,t,d,_,_,_,_,_,_,_,_,fr⟩ := alloc_exec stack slots dec
      have eq := (fr ob (.inr (by simp [dest]))).2
      obtain ⟨call,_,special⟩ := dispatch_exec d hb (eq.trans dest) room
      have ok := special_ok top
      refine ⟨_,_,[],ok,by have := special_size bits; simp; omega,
        a _ _ (t _ _ (ExS.seq call (ExS.seq_ret (special (List.ne_nil_of_length_pos ok.pos))))),
        by simp,?_⟩
      intro i ne live; rw [Mem.upd_ne _ _ ne]; exact (fr i live).2
    have finite : (Binary64.ofBits bits).Finite := by
      unfold Binary64.ofBits at top ⊢
      simp only [Binary64.Finite] at *
      constructor <;> omega
    have hbt : bitsToken bits = finiteTokenAll bits finite := bitsToken_of_finite hb finite
    rw [hbt]
    obtain ⟨lc,mem,extra,run,written,sz,frame,ok⟩ :=
      dtoa_correct (l := l) rfl rfl hb finite dest room stack slots
    obtain ⟨pos,nz,render⟩ := fmt_bytes ok
    exact ⟨lc,mem,extra,⟨pos,nz,fun _ => ⟨ok,render⟩,fun h => False.elim (top h)⟩,
      sz,run,written,frame⟩
  obtain ⟨lc,mem,extra,ok,sz,run,written,frame⟩ := exec
  obtain ⟨K,call⟩ := callFunc_of_ExS (p := Gen.prog) (f := 372) (fn := Gen.tg3json__dtoa_c)
    (args := [.f64 bits,.ptr ob oo]) rfl rfl run
  refine ⟨mem,extra,K,ok,sz,written,?_,call⟩
  funext i
  by_cases eq : i = ob
  · subst i; rw [restore_live (by simp [dest]),written,Mem.upd_same]
  rw [Mem.upd_ne _ _ eq]
  by_cases heap : i < stackBlockBase
  · exact (restore_heap heap).trans (frame i eq (.inl heap))
  cases live : m i with
  | none => exact restore_new (by omega) live
  | some data =>
    have h : (m i).isSome := by simp [live]
    exact (restore_live h).trans ((frame i eq (.inr h)).trans live)

theorem run_total (hb : bits < 2^64) :
    ∃ K, Token bits (bitsToken bits) ∧ (bitsToken bits).length ≤ 49 ∧
      ∀ n, K ≤ n → run n bits = some (bitsToken bits) := by
  have stack : StackPrefix memory 0 := by
    refine ⟨by decide,by intro i hi; omega,?_⟩
    intro i _ _
    simp [memory,stackSlot,stackBlockBase,show 4000000000 + i ≠ 1 by omega]
  obtain ⟨mem,extra,K,ok,sz,written,_,call⟩ := call_correct (ob := 1) (oo := 0)
    (blk := List.replicate 64 0) hb rfl (by simp) stack (by decide)
  refine ⟨K,ok,by omega,?_⟩
  intro n hn
  have small : (bitsToken bits).length < 64 := by omega
  have h := call n hn
  rw [Nat.zero_add] at h
  unfold run
  rw [show Gen.fid_tg3json__dtoa_c = 372 from rfl,h]
  simp [written,splice,List.append_assoc,small,ok.pos,ok.clean]

private theorem call_mono {p : Prog} {n k f : Nat} {args : List Val} {v : Val} {out : Mem}
    (ok : callFunc p n f args m = .ok (some v,out)) (le : n ≤ k) :
    callFunc p k f args m = .ok (some v,out) := by
  unfold callFunc at ok ⊢
  cases h : p f with
  | none => simp [h] at ok
  | some fn =>
    rw [h] at ok
    simp only at ok ⊢
    split at ok
    · rename_i len
      rw [ite_eq_left len]
      split at ok <;> try solve | cases ok
      rename_i value state run
      rw [execStmt_mono run le]; exact ok
    · contradiction

/-- The contract holds for any successful fuel budget, including budgets
    below the sufficient bound given by the constructive execution proof. -/
theorem run_correct {fuel : Nat} {t : Block} (hb : bits < 2^64)
    (ok : run fuel bits = some t) : Token bits t ∧ t.length ≤ 49 := by
  obtain ⟨K,valid,len,all⟩ := run_total hb
  obtain ⟨out,buf,call,stored,read,pos,small,nz⟩ := run_sound ok
  have atK := all (max K fuel) (by omega)
  unfold run at atK
  rw [show Gen.fid_tg3json__dtoa_c = 372 from rfl,
    call_mono call (show fuel ≤ max K fuel by omega)] at atK
  simp [stored,read,pos,small,nz] at atK
  rw [atK]
  exact ⟨valid,len⟩

theorem validate_iff {fuel : Nat} {t : Block} (hb : bits < 2^64) :
    validate renderToken fuel bits t = true ↔ run fuel bits = some t := by
  refine ⟨fun ok => (validate_sound _ ok).1,?_⟩
  intro ok
  simp only [validate,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq,checkToken_iff]
  refine ⟨ok,?_⟩
  by_cases top : (Binary64.ofBits bits).exp = 2047
  · exact .inl top
  have finite : (Binary64.ofBits bits).Finite := by
    unfold Binary64.ofBits at top ⊢
    simp only [Binary64.Finite] at *
    constructor <;> omega
  obtain ⟨fmt,render⟩ := (run_correct hb ok).1.finite finite
  exact .inr (render.symm ▸ fmt)

private theorem b64Bits_lt_64 (x : Binary64) (hx : x.Finite) : b64Bits x < 2^64 := by
  unfold b64Bits
  have he : x.exp ≤ 2046 := Nat.le_of_lt_succ hx.1
  have hm : x.mant ≤ 2^52 - 1 := Nat.le_pred_of_lt hx.2
  cases x.sign <;> simp <;> omega

noncomputable def canonicalToken (bits : Nat) : Block :=
  if _h : bits < 2^64 then bitsToken bits else [48]

theorem canonicalToken_ok (hb : bits < 2^64) :
    Token bits (canonicalToken bits) ∧ (canonicalToken bits).length ≤ 49 := by
  simp only [canonicalToken, hb, ↓reduceDIte]
  obtain ⟨K, htok, hlen, _⟩ := run_total hb
  exact ⟨htok, hlen⟩

/-- A deterministic formatter obtained from the verified translated dtoa. -/
noncomputable def canonicalFmt (x : Binary64) : Block :=
  renderToken (canonicalToken (b64Bits x))

theorem canonicalFmt_ok (x : Binary64) (finite : x.Finite) :
    Write.FmtOk (canonicalFmt x) x := by
  have hb : b64Bits x < 2^64 := b64Bits_lt_64 x finite
  obtain ⟨tok, _⟩ := canonicalToken_ok hb
  have bitsEq : Binary64.ofBits (b64Bits x) = x := _root_.GlTF.C.Proofs.ofBits_b64Bits (x:=x) finite
  have finite' : (Binary64.ofBits (b64Bits x)).Finite := by simpa [bitsEq] using finite
  obtain ⟨fmtOk, rtEq⟩ := tok.finite finite'
  simpa [canonicalFmt, bitsEq, rtEq] using fmtOk

theorem canonicalFmt_token (x : Binary64) (finite : x.Finite) :
    ∃ t, Token (b64Bits x) t ∧ canonicalFmt x = renderToken t := by
  have hb : b64Bits x < 2^64 := b64Bits_lt_64 x finite
  obtain ⟨tok, _⟩ := canonicalToken_ok hb
  exact ⟨canonicalToken (b64Bits x), tok, rfl⟩

end GlTF.C.Proofs.Dtoa
