import GlTF.C.Proofs.T7Owned
import GlTF.C.Proofs.T7B64

/-! Construction of the temporary data URI (338). -/
namespace GlTF.C.Proofs.Convert.Record.Uri
open GlTF GlTF.C GlTF.Json GlTF.Write
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

def bytes (bs : Bytes) := embedPrefix ++ b64Encode bs
def count (bs : Bytes) := (bs.length + 2) / 3 * 4
def one := Expr.cast IntTy.u64 (.const (.int IntTy.u32 1))
def plen := Expr.bin .sub (some IntTy.u64) (.const (.int IntTy.u64 38)) one
def plus (x y : Expr) := Expr.bin .add (some IntTy.u64) x y
def copy := Stmt.seq (.memcpy (.var 6) (.var 3) (.var 4))
  (.memcpy (.index (.var 6) (.var 4) 1) (.var 5) (plus (.var 2) one))

theorem evPlen {s : State} : EvE Gen.prog s plen (.int IntTy.u64 37) :=
  EvE.bin (EvE.const _) (EvE.cast (EvE.const _) (v := .int IntTy.u64 1) rfl) rfl

theorem evOne {s : State} : EvE Gen.prog s one (.int IntTy.u64 1) := EvE.cast (EvE.const _) rfl

theorem prefixLen : embedPrefix.length = 37 := rfl

theorem copied {m : Mem} {l : Locals} {u e n : Nat} {blk enc : Block}
    (lit : m 4096 = some Gen.literals) (dst : m u = some blk) (src : m e = some (enc ++ [0]))
    (ne : u ≠ e) (nu : u ≠ 4096) (len : blk.length = 37+n+1) (size : enc.length = n)
    (small : n+1 < 18446744073709551616)
    (h2 : l 2 = some (.int IntTy.u64 n)) (h3 : l 3 = some (.ptr 4096 7174))
    (h4 : l 4 = some (.int IntTy.u64 37)) (h5 : l 5 = some (.ptr e 0)) (h6 : l 6 = some (.ptr u 0)) :
    ExS Gen.prog ⟨l,m,false⟩ copy .normal ⟨l,m.upd u ((embedPrefix ++ enc) ++ [0]),false⟩ := by
  let tmp := embedPrefix ++ blk.drop 37
  let mid := m.upd u tmp
  have plen' : tmp.length = 37+n+1 := by simp [tmp,prefixLen,len]; omega
  have read : readBytes m 4096 7174 37 = .ok embedPrefix := by
    have eq : (Gen.literals.drop 7174).take 37 = embedPrefix := rfl
    have len := congrArg List.length eq
    rw [List.length_take,List.length_drop,prefixLen] at len
    have bound : 7174+37 ≤ Gen.literals.length := by omega
    simp only [readBytes,lit,ite_eq_left bound,eq]
  have first : memcpyMem m (.ptr u 0) (.ptr 4096 7174) 37 = .ok mid := by
    simp [memcpyMem,nu,read,writeBytes,dst,prefixLen,len,mid,tmp]; omega
  have pos : ptrAddN mid (.ptr u 0) (37*1) = .ok (.ptr u 37) := by
    simp [ptrAddN,mid,plen']; omega
  have take : tmp.take 37 = embedPrefix := by
    rw [← prefixLen]
    simp [tmp]
  have drop : tmp.drop (37 + (n+1)) = [] := List.drop_eq_nil_of_le (by omega)
  have rd : readBytes mid e 0 (n+1) = .ok (enc ++ [0]) := by
    simp [readBytes,mid,ne.symm,src,size,List.take_of_length_le (l := enc ++ [0])
      (show (enc ++ [0]).length ≤ n+1 by simp [size])]
  have second : memcpyMem mid (.ptr u 37) (.ptr e 0) (n+1) =
      .ok (m.upd u ((embedPrefix ++ enc) ++ [0])) := by
    have hm : mid u = some tmp := by simp [mid]
    simp [memcpyMem,ne,rd,writeBytes,hm,size,plen',take,← Nat.add_assoc]
    <;> simp [mid,drop,Nat.add_assoc]
  exact ExS.seq (ExS.memcpy (.var h6) (.var h3) (.var h4) rfl first)
    (ExS.memcpy (EvE.index (.var h6) (.var h4) pos) (.var h5)
      (EvE.bin (.var h2) evOne (evalBinAddU64NZ n 1 (by omega) (by decide) small)) rfl second)

def Made (m out : Mem) (p : Val) (bs : Bytes) :=
  (p = .null ∧ ∀ x, x ≠ allocMetaBlockId → out x = m x) ∨
  ∃ u, p = .ptr u 0 ∧ Fresh m u ∧ out u = some (bytes bs ++ [0]) ∧
    ∀ x, x ≠ u → x ≠ allocMetaBlockId → out x = m x

theorem makeUri {m : Mem} {ib io : Nat} {bs : Bytes}
    (lit : m 4096 = some Gen.literals) (src : Slice m ib io bs) (small : bs.length < 4611686018427387904) :
    ∃ last out p, ExS Gen.prog
      ⟨frameLocals [0,1,2] [.ptr ib io,.int IntTy.u64 bs.length,.int IntTy.u64 (count bs)],m,false⟩
      Gen.tg3__make_buffer_uri.body (.ret (some p)) ⟨last,out,false⟩ ∧ Made m out p bs := by
  let n := count bs
  have cap : 37+n+1 < 18446744073709551616 := by unfold n count; omega
  let lc := frameLocals [0,1,2] [.ptr ib io,.int IntTy.u64 bs.length,.int IntTy.u64 n]
  let l4 := (lc.upd 3 (.ptr 4096 7174)).upd 4 (.int IntTy.u64 37)
  let enc := frameLocals [0,1,2] [.ptr ib io,.int IntTy.u64 bs.length,.null]
  have ev : EvArgs Gen.prog ⟨l4,m,false⟩ [.var 0,.var 1,.const .null]
      [.ptr ib io,.int IntTy.u64 bs.length,.null] := .cons (.var rfl) (.cons (.var rfl) (.cons (.const _) .nil))
  obtain ⟨oid,m1,ha⟩ := string_alloc_result m (n+1)
  cases oid with
  | none =>
    obtain ⟨_,ex,rfl⟩ := b64_encode_body_fail enc m m1 _ rfl small ha
    exact ⟨_,_,_,ExS.seq (ExS.set (EvE.const _)) (ExS.seq (ExS.set evPlen)
      (ExS.seq (ExS.call_dst (fn := Gen.tg3__b64_encode) ev rfl rfl ex)
        (ExS.seq_ret (ExS.ite (bc := true) (evLnotNull (EvE.var rfl)) rfl (ExS.ret (EvE.const _)))))),
      .inl ⟨rfl,fun _ _ => rfl⟩⟩
  | some e =>
    obtain ⟨blk,hm,space,data⟩ := src.data
    obtain ⟨_,m2,ex,he,stored,empty,_⟩ := b64_encode_body_success enc m ib io bs.length e m1 blk bs
      rfl rfl (.inl rfl) hm space data rfl small (lowMeta src.low) ha
    have low := (Alloc.allocStep_success ha).2.1
    have fr (x : Nat) (xe : x ≠ e) (xm : x ≠ allocMetaBlockId) : m2 x = m x := by
      rcases stored with ⟨_,eq⟩ | ⟨_,_,_,bad,_⟩
      · rw [eq,Mem.upd_ne _ _ xe,Alloc.allocStep_success_other ha xm xe]
      · change some Val.null = some (.ptr _ _) at bad
        cases bad
    have le : 4096 ≠ e := by intro h; rw [← h,lit] at empty; contradiction
    have lit2 := (fr 4096 le (by decide)).trans lit
    let l5 := l4.upd 5 (.ptr e 0)
    have size : EvE Gen.prog ⟨l5,m2,false⟩ (plus (plus (.var 4) (.var 2)) one) (.int IntTy.u64 (37+n+1)) :=
      .bin (.bin (.var rfl) (.var rfl) (evalBinAddU64NZ 37 n (by decide) (by omega) (by omega)))
        evOne (evalBinAddU64NZ _ _ (by omega) (by decide) cap)
    obtain ⟨id,m3,hb⟩ := string_alloc_result m2 (37+n+1)
    have alloc := exs_alloc_dst (d := 6) size hb
    have call := ExS.call_dst (d := 5) (f := 251) (fn := Gen.tg3__b64_encode) ev rfl rfl ex
    cases id with
    | none =>
      have eq := Alloc.allocStep_failure hb
      subst m3
      refine ⟨_,_,_,ExS.seq (ExS.set (EvE.const _)) (ExS.seq (ExS.set evPlen)
        (ExS.seq call (ExS.seq (ExS.ite (bc := false) (evLnotPtr (EvE.var (v := .ptr e 0) rfl)) rfl ExS.skip)
        (ExS.seq alloc (ExS.seq (ExS.ite (bc := false) (EvE.var (v := .null) rfl) rfl ExS.skip)
          (ExS.seq (ExS.freeAny (EvE.var rfl) rfl (lowMeta low) he) (ExS.ret (EvE.var (v := .null) rfl)))))))),
        .inl ⟨rfl,?_⟩⟩
      intro x xm
      by_cases xe : x = e
      · simp [Mem.erase,xe,empty]
      · simp [Mem.erase,xe,fr x xe xm]
    | some u =>
      obtain ⟨fresh,ul,buf,dst,len⟩ := Alloc.allocStep_success hb
      have ue : u ≠ e := by intro h; rw [h,he] at fresh; contradiction
      have nu : u ≠ 4096 := by intro h; rw [h,lit2] at fresh; contradiction
      have he' := (Alloc.allocStep_success_other hb (lowMeta low) ue.symm).trans he
      have cp := copied (l := l5.upd 6 (.ptr u 0))
        ((Alloc.allocStep_success_other hb (by decide) nu.symm).trans lit2)
        dst he' ue nu len (b64Encode_length bs) (by omega) rfl rfl rfl rfl rfl
      have live : (m3.upd u (bytes bs ++ [0])) e = some (b64Encode bs ++ [0]) := by simp [ue.symm,he']
      refine ⟨_,_,_,ExS.seq (ExS.set (EvE.const _)) (ExS.seq (ExS.set evPlen)
        (ExS.seq call (ExS.seq (ExS.ite (bc := false) (evLnotPtr (EvE.var (v := .ptr e 0) rfl)) rfl ExS.skip)
        (ExS.seq alloc (ExS.seq (ExS.ite (bc := true) (EvE.var (v := .ptr u 0) rfl) rfl cp)
          (ExS.seq (ExS.freeAny (EvE.var rfl) rfl (lowMeta low) live) (ExS.ret (EvE.var (v := .ptr u 0) rfl)))))))),
        .inr ⟨u,rfl,⟨ul,(fr u ue (lowMeta ul)).symm.trans fresh⟩,by simp [Mem.erase,ue,bytes],?_⟩⟩
      intro x xu xm
      by_cases xe : x = e
      · simp [Mem.erase,xe,empty]
      · simp [Mem.erase,xe,xu,Alloc.allocStep_success_other hb xm xu,fr x xe xm]

end GlTF.C.Proofs.Convert.Record.Uri
