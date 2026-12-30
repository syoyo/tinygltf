import GlTF.C.Proofs.T7Tree

/-!
# T7: NUL-terminated string value construction (`tg3json_value_init_string`)

`tg3json_value_init_string` (function id 270) computes `strlen` for a non-null
string pointer and delegates to `tg3json_value_init_string_n` (id 262).
`value_init_string_correct` refines that wrapper for a non-null `str` whose
NUL terminator is in bounds of its block.
-/

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json GlTF.FromJson
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem strlenFrom_le_len (blk : Block) (o e : Nat)
    (h : strlenFrom blk o = some e) : e ≤ blk.length := by
  induction h1 : (blk.length - o) generalizing o with
  | zero =>
    have ho : ¬ o < blk.length := by omega
    rw [strlenFrom, dif_neg ho] at h
    cases h
  | succ n ih =>
    have ho : o < blk.length := by omega
    rw [strlenFrom, dif_pos ho] at h
    by_cases hb : blk[o] = 0
    · simp [hb] at h
      subst h
      omega
    · simp [hb] at h
      have := ih (o + 1) h (by omega)
      omega

theorem value_init_string_correct
    (lc : Locals) (m : Mem) (ob oo sb so : Nat) (blk sblk : Block) (len : Nat)
    (h0 : lc 0 = some (.ptr ob oo))
    (h1 : lc 1 = some (.ptr sb so))
    (hm : m ob = some blk) (hoo : oo + 24 ≤ blk.length)
    (hms : m sb = some sblk) (hstr : strlenFrom sblk so = some (so + len))
    (hsbne : sb ≠ ob) (hmeta : ob ≠ allocMetaBlockId)
    (hsmeta : sb ≠ allocMetaBlockId)
    (hlt : len + 1 < 18446744073709551616)
    (halloc : allocStep (m.upd ob (splice (valInitBlock blk oo) oo (encodeLE 4 4)))
      (len + 1) = .ok (some nb, m2)) :
    let B0 := valInitBlock blk oo
    let B1 := splice B0 oo (encodeLE 4 4)
    let bytes := (sblk.drop so).take len
    let B2 := splice B1 (oo + 8) (encodeLE 8 (ptrPack (.ptr nb 0)))
    let B3 := splice B2 (oo + 16) (encodeLE 8 len)
    ∃ lc' : Locals,
      ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_value_init_string.body
        (.ret (some (.int IntTy.i32 1)))
        ⟨lc', (m2.upd nb (bytes ++ [0])).upd ob B3, false⟩ ∧
      ValAt ((m2.upd nb (bytes ++ [0])).upd ob B3) ob oo (.string bytes) [nb] := by
  intro B0 B1 bytes B2 B3
  have hle : so + len ≤ sblk.length := by
    have h := strlenFrom_le_len sblk so (so + len) hstr
    omega
  have hstrlenAt : strlenAt m (.ptr sb so) = .ok (.int IntTy.u64 len) := by
    simp [strlenAt, hms, hstr]
  have hcond : EvE Gen.prog ⟨lc, m, false⟩
      (.cond (.var 1) (.strlen (.var 1)) (.cast IntTy.u64 (.const (.int IntTy.i32 0))))
      (.int IntTy.u64 len) := by
    apply EvE.cond_true (EvE.var h1) (by simp [truthy]) rfl
    exact EvE.strlen (EvE.var h1) hstrlenAt
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩
      [.var 0, .var 1, .cond (.var 1) (.strlen (.var 1)) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))]
      [.ptr ob oo, .ptr sb so, .int IntTy.u64 len] :=
    EvArgs.cons (evVarAt h0) (EvArgs.cons (evVarAt h1) (EvArgs.cons hcond EvArgs.nil))
  obtain ⟨lc1, hexs1, hval1⟩ :=
    value_init_string_n_correct
      (frameLocals Gen.tg3json_value_init_string_n.params
        [.ptr ob oo, .ptr sb so, .int IntTy.u64 len]) m ob oo sb so blk sblk len
      (by rfl) (.inl rfl) (by rfl)
      hm hoo hms hle hsbne hmeta hsmeta hlt (nb := nb) (m2 := m2) halloc
  have hcall : ExS Gen.prog ⟨lc, m, false⟩
      (.call (some 2) 262 [.var 0, .var 1,
        .cond (.var 1) (.strlen (.var 1)) (.cast IntTy.u64 (.const (.int IntTy.i32 0)))])
      .normal ⟨lc.upd 2 (.int IntTy.i32 1),
        (m2.upd nb (bytes ++ [0])).upd ob B3, false⟩ :=
    ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := 2) (f := 262)
      (fn := Gen.tg3json_value_init_string_n) hargs rfl rfl hexs1
  have hbody : ExS Gen.prog ⟨lc, m, false⟩ Gen.tg3json_value_init_string.body
      (.ret (some (.int IntTy.i32 1)))
      ⟨lc.upd 2 (.int IntTy.i32 1), (m2.upd nb (bytes ++ [0])).upd ob B3, false⟩ := by
    have hret : ExS Gen.prog ⟨lc.upd 2 (.int IntTy.i32 1), (m2.upd nb (bytes ++ [0])).upd ob B3, false⟩
        (.ret (some (.var 2))) (.ret (some (.int IntTy.i32 1))) _ :=
      ExS.ret (evVarAt (ro := false) (i := 2) (v := .int IntTy.i32 1) (by simp))
    exact ExS.seq hcall hret
  exact ⟨_, hbody, hval1⟩
