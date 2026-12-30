import GlTF.C.Proofs.T7DtoaLoop
import GlTF.C.Proofs.T7Fdd

namespace GlTF.C.Proofs.DtoaDigits
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

def skipStatements : Nat → Stmt → Stmt
  | n+1, .seq _ b => skipStatements n b
  | _, s => s

def layout := skipStatements 31 Gen.tg3json__dtoa_c.body

theorem suffix_eq : skipStatements 29 Gen.tg3json__dtoa_c.body =
    .seq Gen.tg3json__dtoa_c_loop1 (.seq Gen.tg3json__dtoa_c_loop2 layout) := by rfl

theorem digit_length {c : Nat} (nz : c % 10 ≠ 0) (cap : c < 10^17) :
    1 ≤ (decDigits c).length ∧ (decDigits c).length ≤ 17 := by
  rw [← lsdDigits_reverse_eq c (by omega),List.length_reverse]
  refine ⟨?_,lsdDigits_len_lt_10pow 17 c cap⟩
  rw [lsdDigits_cons c (by omega)]
  simp

private theorem cast_small {n : Nat} (h : n < 2147483648) :
    evalCast IntTy.i32 (.int IntTy.u64 n) = .ok (.int IntTy.i32 n) := by
  simp [evalCast,IntTy.u64,IntTy.i32,IntTy.modulus,Nat.mod_eq_of_lt (show n < 4294967296 by omega)]

def digitBlock (scratch : Block) (c : Nat) := splice scratch 0 (decDigits c ++ [0])

theorem digitBlock_len {scratch : Block} {c : Nat} (space : scratch.length = 20)
    (nz : c % 10 ≠ 0) (cap : c < 10^17) : (digitBlock scratch c).length = 20 := by
  have := digit_length nz cap
  rw [digitBlock,splice_length,space]
  simp; omega

theorem layout_exec {l : Locals} {m : Mem} {ob oo db bits c : Nat} {e : Int}
    {blk scratch : Block} (po : l 1 = some (.ptr ob oo)) (pb : l 2 = some (.int IntTy.u64 bits))
    (pc : l 7 = some (.int IntTy.u64 c)) (pe : l 9 = some (.int IntTy.i32 (IntTy.i32.wrap e)))
    (pd : l 12 = some (.ptr db 0)) (hb : bits < 2^64)
    (nz : c % 10 ≠ 0) (cap : c < 10^17) (lo : -341 ≤ e) (hi : e ≤ 327)
    (sep : ob ≠ db) (dest : m ob = some blk) (room : oo+64 ≤ blk.length)
    (tmp : m db = some scratch) (space : scratch.length = 20) :
    let buf := digitBlock scratch c
    let n := (decDigits c).length
    let neg := bits / 2^63
    let result := fddSpec buf 0 n (fddOutputExpBits e n)
      (by unfold buf; rw [digitBlock_len space nz cap]; decide) e (if neg = 0 then 0 else 1)
    ∃ out mem, ExS Gen.prog ⟨l,m,false⟩ layout
      (.ret (some (.ptr ob (oo+result.2)))) ⟨out,mem,false⟩ ∧
      mem = (m.upd db buf).upd ob (splice blk oo
        ((if neg = 0 then ([] : Block) else [45]) ++ result.1)) := by
  intro buf n neg result
  obtain ⟨pos,sz⟩ := digit_length nz cap
  obtain ⟨m1,write,eq⟩ := utoa_call_dst_sized (lc := l) (d := 11)
    (EvE.var pc) (EvE.var pd) (by omega) (by omega) tmp
  have tmp1 : m1 db = some buf := by rw [eq]; exact Mem.upd_same _ _ _
  have dst1 : m1 ob = some blk := by simp [eq,sep,dest]
  let l1 := l.upd 11 (.int IntTy.u64 n)
  have hlen : 0+n ≤ buf.length := by
    unfold buf n; rw [digitBlock_len space nz cap]; omega
  have sign : EvE Gen.prog ⟨l1,m1,false⟩ (.cast IntTy.i32 (.bin .shr (some IntTy.u64)
      (.var 2) (.const (.int IntTy.i32 63)))) (.int IntTy.i32 neg) :=
    EvE.cast (EvE.bin (.var (by simp [l1,pb])) (.const _) (td_evalBin_shr_u64 bits 63 hb (by decide)))
      (cast_small (by omega))
  have len : EvE Gen.prog ⟨l1,m1,false⟩ (.cast IntTy.i32 (.var 11)) (.int IntTy.i32 n) :=
    EvE.cast (.var (by simp [l1])) (cast_small (by unfold n; omega))
  obtain ⟨mem,format,final⟩ := format_decimal_digits_call_dst (oo := oo) (d := 13) (deInt := e)
    (EvE.var (i := 1) (by simp [l1,po])) (EvE.var (i := 12) (by simp [l1,pd])) len
    (EvE.var (i := 9) (by simp [l1,pe])) sign (sx_i32_wrap_lt e)
    (sx_i32_toInt_wrap e (by omega) (by omega)) (by omega) (by omega) pos
    (by unfold n; omega) hlen tmp1 sep dst1 (by unfold n; omega)
  exact ⟨_,mem,ExS.seq write (ExS.seq format (ExS.ret (.var (by simp [result])))),by rw [final,eq]; rfl⟩

end GlTF.C.Proofs.DtoaDigits
