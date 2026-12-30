/-
  T7: Shared invariants for the JSON text serializer.

  `SerFrame` packages static facts about the buffer-struct block `b`, the
  64-byte scratch block `nn` (`numbuf` / `escbuf`) and the protected set `S`
  of read-only blocks (tree blocks and the literal block 4096). `BufState`
  tracks the serializer buffer contents together with the frame condition
  on `S`, the 64-byte liveness of `nn`, and exclusion of `reserveOldIds` for
  `S ∪ {nn}` — the exact side conditions of `AppendPost.frame`.
-/
import GlTF.C.Proofs.T7NonFinite
import GlTF.C.Proofs.T7KeyColon
import GlTF.C.Proofs.T7RealTokenAt
import GlTF.C.Proofs.T7IntToken
import GlTF.C.Proofs.T7LitToken
import GlTF.C.Proofs.T7OpenBracket
import GlTF.C.Proofs.ExtStep
import GlTF.WriteText

namespace GlTF.C.Proofs
open GlTF GlTF.C GlTF.Json
open GlTF.C.Gen
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- Static frame assumptions for a serializer run rooted at initial memory `m0`. -/
structure SerFrame (m0 : Mem) (b nn : Nat) (S : Nat → Prop) : Prop where
  nn_ne_b : nn ≠ b
  nn_ne_meta : nn ≠ allocMetaBlockId
  not_S_b : ¬ S b
  not_S_nn : ¬ S nn
  S_ne_meta : ∀ x, S x → x ≠ allocMetaBlockId
  S_live0 : ∀ x, S x → ∃ blk, m0 x = some blk

/-- Invariant for the serializer buffer `b` (at offset 0) and scratch block `nn`
    relative to protected set `S` in initial memory `m0`. -/
structure BufState (m0 m : Mem) (b nn : Nat) (S : Nat → Prop) (text : Block) : Prop where
  holds : ∃ blk ptr cap, WriterBuffer m b 0 blk ptr text.length cap ∧ BufferText m ptr text ∧
    (∀ x, (S x ∨ x = nn) → x ∉ reserveOldIds ptr)
  frame : ∀ x, S x → m x = m0 x
  nn_blk : ∃ nb, m nn = some nb ∧ nb.length = 64
  stack_eq : ∀ x, stackBlockBase ≤ x → x < stackBlockBase + 65536 → x ≠ b → x ≠ nn →
    m x = m0 x

theorem BufState.bh {m0 m b nn text} {S : Nat → Prop}
    (hs : BufState m0 m b nn S text) : BufferHolds m b 0 text := by
  obtain ⟨blk, ptr, cap, hw, ht, _⟩ := hs.holds
  exact ⟨blk, ptr, cap, hw, ht⟩

theorem writerBuffer_upd_other' {m : Mem} {b o len cap eb : Nat} {blk : Block}
    {ptr : Val} (hw : WriterBuffer m b o blk ptr len cap) (heb : eb ≠ b)
    (hxo : eb ∉ reserveOldIds ptr) (eb' : Block) :
    WriterBuffer (m.upd eb eb') b o blk ptr len cap := by
  refine ⟨by simpa [Mem.upd, heb, Ne.symm heb] using hw.live, hw.nonmeta, hw.size, hw.parser,
    hw.data, hw.length, hw.capacity, hw.bound, hw.fits, ?_⟩
  rcases hw.storage with ⟨hn, hc⟩ | ⟨db, bytes, hp, hdb, hmdb, hcap, hbd, hmeta⟩
  · exact Or.inl ⟨hn, hc⟩
  · right
    have hde : db ≠ eb := by
      intro heq
      apply hxo
      simp [hp, heq, reserveOldIds]
    exact ⟨db, bytes, hp, hdb, by simpa [Mem.upd, hde] using hmdb, hcap, hbd, hmeta⟩

theorem bufferText_upd_other' {m : Mem} {ptr : Val} {text : Block}
    {eb : Block} {ebId : Nat} (ht : BufferText m ptr text)
    (hxo : ebId ∉ reserveOldIds ptr) : BufferText (m.upd ebId eb) ptr text := by
  rcases ht with ⟨hn, rfl⟩ | ⟨d, bytes, hp, hmd, htk⟩
  · exact Or.inl ⟨hn, rfl⟩
  · right
    have hde : d ≠ ebId := by
      intro heq
      apply hxo
      simp [hp, heq, reserveOldIds]
    exact ⟨d, bytes, hp, by simpa [Mem.upd, hde] using hmd, htk⟩

theorem BufState.ne_b {m0 m : Mem} {b nn : Nat} {S : Nat → Prop} {text : Block}
    (hf : SerFrame m0 b nn S) (hs : BufState m0 m b nn S text) {x : Nat} (hx : S x) : x ≠ b := by
  intro heq
  subst x
  exact hf.not_S_b hx

theorem BufState.ne_nn {m0 m : Mem} {b nn : Nat} {S : Nat → Prop} {text : Block}
    (hf : SerFrame m0 b nn S) (hs : BufState m0 m b nn S text) {x : Nat} (hx : S x) : x ≠ nn := by
  intro heq
  subst x
  exact hf.not_S_nn hx

theorem BufState.mem_some {m0 m : Mem} {b nn : Nat} {S : Nat → Prop} {text : Block}
    (hf : SerFrame m0 b nn S) (hs : BufState m0 m b nn S text) {x : Nat} (hx : S x) :
    ∃ blk, m x = some blk := by
  obtain ⟨blk, hblk⟩ := hf.S_live0 x hx
  exact ⟨blk, by rw [hs.frame x hx]; exact hblk⟩

/-- Transfer `BufState` across an update of `nn` by a block of the same length. -/
theorem BufState.upd_nn {m0 m : Mem} {b nn : Nat} {S : Nat → Prop} {text : Block}
    {nblk nb' : Block} (hs : BufState m0 m b nn S text) (hf : SerFrame m0 b nn S)
    (hm : m nn = some nblk) (hnlen : nb'.length = nblk.length) :
    BufState m0 (m.upd nn nb') b nn S text := by
  obtain ⟨blk, ptr, cap, hw, ht, hxo⟩ := hs.holds
  have hxo' := hxo nn (Or.inr rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨blk, ptr, cap, writerBuffer_upd_other' hw hf.nn_ne_b hxo' nb',
      bufferText_upd_other' ht hxo', ?_⟩
    intro x hx
    exact hxo x hx
  · intro x hx
    rw [Mem.upd_ne _ _ (hs.ne_nn hf hx)]
    exact hs.frame x hx
  · have h64 : nb'.length = 64 := by
      rw [hnlen]
      obtain ⟨nb0, hnb0, h64⟩ := hs.nn_blk
      rw [hm] at hnb0
      cases hnb0
      exact h64
    exact ⟨nb', by simp [Mem.upd], h64⟩
  · intro x lo hi hxb hxn
    rw [Mem.upd_ne _ _ hxn]
    exact hs.stack_eq x lo hi hxb hxn

/-- From `AppendPost` on both branches, protected blocks and `nn` are unchanged
    in value (for `nn`, the exact block pointer is preserved). -/
theorem appendPost_kept {m0 m out : Mem} {b nn : Nat} {S : Nat → Prop} {text xs : Block}
    {blk : Block} {ptr r : Val} {cap : Nat}
    (hf : SerFrame m0 b nn S) (hs : BufState m0 m b nn S text)
    (hw : WriterBuffer m b 0 blk ptr text.length cap)
    (hxo : ∀ x, (S x ∨ x = nn) → x ∉ reserveOldIds ptr)
    (post : AppendPost m out b 0 text.length cap ptr xs r) :
    (∀ x, S x → out x = m0 x) ∧ (∀ nb, m nn = some nb → out nn = some nb) := by
  constructor
  · intro x hx
    obtain ⟨src, hsrc⟩ := hs.mem_some hf hx
    have h1 : out x = some src := post.frame hw hsrc (hs.ne_b hf hx) (hf.S_ne_meta x hx) (hxo x (Or.inl hx))
    rw [h1, ← hsrc, hs.frame x hx]
  · intro nb hnb
    exact post.frame hw hnb hf.nn_ne_b hf.nn_ne_meta (hxo nn (Or.inr rfl))

/-- `BufState` after a successful `AppendPost`. -/
theorem bufState_of_appendPost_succ {m0 m out : Mem} {b nn : Nat} {S : Nat → Prop} {text xs : Block}
    {blk : Block} {ptr : Val} {cap : Nat}
    (hf : SerFrame m0 b nn S) (hs : BufState m0 m b nn S text)
    (hw : WriterBuffer m b 0 blk ptr text.length cap) (ht : BufferText m ptr text)
    (hxo : ∀ x, (S x ∨ x = nn) → x ∉ reserveOldIds ptr)
    (post : AppendPost m out b 0 text.length cap ptr xs (.int IntTy.i32 1)) :
    BufState m0 out b nn S (text ++ xs) := by
  obtain ⟨hframe, hnn⟩ := appendPost_kept hf hs hw hxo post
  obtain ⟨t, d, nc, bs, hw', ht', _, _⟩ := post.success hw ht
  have hxo' : ∀ x, (S x ∨ x = nn) → x ∉ reserveOldIds (.ptr d 0) := by
    intro x hx
    rcases hx with hxS | hxn
    · obtain ⟨src, hsrc⟩ := hs.mem_some hf hxS
      exact (ext_block_of_post post hw hw' hsrc (hs.ne_b hf hxS) (hf.S_ne_meta x hxS)
        (hxo x (Or.inl hxS))).2
    · subst x
      obtain ⟨nb0, hnb0, _⟩ := hs.nn_blk
      exact (ext_block_of_post post hw hw' hnb0 hf.nn_ne_b hf.nn_ne_meta
        (hxo nn (Or.inr rfl))).2
  refine ⟨⟨t, .ptr d 0, nc, hw', ht', hxo'⟩, hframe, ?_, ?_⟩
  · obtain ⟨nb0, hnb0, hnb64⟩ := hs.nn_blk
    exact ⟨nb0, hnn nb0 hnb0, hnb64⟩
  · intro x lo hi hxb hxn
    rw [post.stack_frame hw lo hi hxb]
    exact hs.stack_eq x lo hi hxb hxn

/-- Uniform postcondition for serializer helper calls returning `int`. -/
def LeafPost (m0 out : Mem) (b nn : Nat) (S : Nat → Prop) (text suffix : Block) (r : Val) : Prop :=
  (r = .int IntTy.i32 1 ∧ BufState m0 out b nn S (text ++ suffix)) ∨
  (r = .int IntTy.i32 0 ∧ ∃ outText, BufState m0 out b nn S outText)

/-- `buf_putc` call with full frame, `nn`-liveness and data-block side conditions. -/
theorem putc_call {lc : Locals} {m m0 : Mem} {b nn d c : Nat} {S : Nat → Prop}
    {text : Block} {ab ac : Expr}
    (hf : SerFrame m0 b nn S)
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ ab (.ptr b 0))
    (hac : EvE Gen.prog ⟨lc, m, false⟩ ac (.int IntTy.i8 c))
    (hs : BufState m0 m b nn S text) (hc : c < 256)
    (hn : text.length + 2 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 257 [ab, ac]) .normal
        ⟨lc.upd d r, out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ BufState m0 out b nn S (text ++ [c.toUInt8])) ∨
       (r = .int IntTy.i32 0 ∧ BufState m0 out b nn S text)) := by
  obtain ⟨blk, ptr, cap, hw, ht, hxo⟩ := hs.holds
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [ab, ac] [.ptr b 0, .int IntTy.i8 c] :=
    EvArgs.cons ha0 (EvArgs.cons hac EvArgs.nil)
  obtain ⟨lf, r, out, hexs, hpost⟩ :=
    buf_putc_correct hw (frameLocals Gen.tg3json__buf_putc.params [.ptr b 0, .int IntTy.i8 c])
      (by rfl) (by rfl) hc hn
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := d) (f := 257)
    (fn := Gen.tg3json__buf_putc) hargs rfl rfl hexs
  have hpc := hpost
  refine ⟨r, out, hcall, ?_⟩
  rcases hpost with ⟨hr0, hout0, _⟩ | ⟨hr1, _⟩
  · subst r
    subst out
    exact Or.inr ⟨rfl, hs⟩
  · subst r
    exact Or.inl ⟨rfl, bufState_of_appendPost_succ hf hs hw ht hxo hpc⟩

/-- `buf_append` call from a protected or `nn` source block. -/
theorem append_call {lc : Locals} {m m0 : Mem} {b nn d s off n : Nat} {S : Nat → Prop}
    {text xs : Block} {srcBlk : Block} {ab asrc an : Expr}
    (hf : SerFrame m0 b nn S)
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ ab (.ptr b 0))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ asrc (.ptr s off))
    (ha2 : EvE Gen.prog ⟨lc, m, false⟩ an (.int IntTy.u64 n))
    (hs : BufState m0 m b nn S text) (hsx : S s ∨ s = nn)
    (hnz : n ≠ 0) (hsrc : m s = some srcBlk)
    (hsize : off + n ≤ srcBlk.length) (hxs : (srcBlk.drop off).take n = xs)
    (hn : text.length + n + 1 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 256 [ab, asrc, an]) .normal
        ⟨lc.upd d r, out, false⟩ ∧
      ((r = .int IntTy.i32 1 ∧ BufState m0 out b nn S (text ++ xs)) ∨
       (r = .int IntTy.i32 0 ∧ BufState m0 out b nn S text)) := by
  subst xs
  obtain ⟨blk, ptr, cap, hw, ht, hxo⟩ := hs.holds
  have hsb : s ≠ b := by
    rcases hsx with h | h
    · exact hs.ne_b hf h
    · subst s; exact hf.nn_ne_b
  have hsm : s ≠ allocMetaBlockId := by
    rcases hsx with h | h
    · exact hf.S_ne_meta s h
    · subst s; exact hf.nn_ne_meta
  have hso := hxo s hsx
  have hargs : EvArgs Gen.prog ⟨lc, m, false⟩ [ab, asrc, an]
      [.ptr b 0, .ptr s off, .int IntTy.u64 n] :=
    EvArgs.cons ha0 (EvArgs.cons ha1 (EvArgs.cons ha2 EvArgs.nil))
  obtain ⟨lf, r, out, hexs, hpost⟩ :=
    buf_append_correct hw (frameLocals Gen.tg3json__buf_append.params
      [.ptr b 0, .ptr s off, .int IntTy.u64 n]) (by rfl) (by rfl) (by rfl) hnz hsrc hsb hsm hso hsize hn
  have hcall := ExS.call_dst (p := Gen.prog) (s := ⟨lc, m, false⟩) (d := d) (f := 256)
    (fn := Gen.tg3json__buf_append) hargs rfl rfl hexs
  have hpc := hpost
  refine ⟨r, out, hcall, ?_⟩
  rcases hpost with ⟨hr0, hout0, _⟩ | ⟨hr1, _⟩
  · subst r
    subst out
    exact Or.inr ⟨rfl, hs⟩
  · subst r
    exact Or.inl ⟨rfl, bufState_of_appendPost_succ hf hs hw ht hxo hpc⟩

/-! ### Small expression and statement helpers -/

theorem serRetI32Const {lc : Locals} {m : Mem} (n : Nat) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.ret (some (.const (.int IntTy.i32 n)))) (.ret (some (.int IntTy.i32 n))) ⟨lc, m, false⟩ :=
  ExS.ret (EvE.const _)

theorem serRetVar {lc : Locals} {m : Mem} {d : Nat} {v : Val} (hd : lc d = some v) :
    ExS Gen.prog ⟨lc, m, false⟩ (.ret (some (.var d))) (.ret (some v)) ⟨lc, m, false⟩ :=
  ExS.ret (evVarAt hd)

theorem serNotI32 {s : State} {e : Expr} {v : Nat} (he : EvE Gen.prog s e (.int IntTy.i32 v)) :
    EvE Gen.prog s (.un .lnot IntTy.i32 e) (boolVal (v = 0)) := by
  refine EvE.un he ?_
  simp [evalUn, truthy, boolVal]

theorem evalBin_gt_i32_ser (a c : Nat) (ha : a < 2147483648) (hc : c < 2147483648) :
    evalBin .gt (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 c) =
      .ok (boolVal (a > c)) := by
  rw [evalBin_gt_i32_toInt a c (by omega) (by omega)]
  simp [IntTy.toInt, IntTy.i32, show ¬ (2147483648 ≤ a) by omega,
    show ¬ (2147483648 ≤ c) by omega, boolVal]

theorem evalBin_add_i32_ser (a b : Nat) (hab : a + b < 2147483648) :
    evalBin .add (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b) =
      .ok (.int IntTy.i32 (a + b)) := by
  have h1 : ¬ (2147483648 ≤ a) := by omega
  have h2 : ¬ (2147483648 ≤ b) := by omega
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, arith, IntTy.inRange, IntTy.minVal,
    IntTy.maxVal, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.i32, h1, h2]
  have hm : ((a : Int) + (b : Int)) % 4294967296 = (a : Int) + (b : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [if_pos (by omega), hm]
  have he : (a : Int) + (b : Int) = ((a + b : Nat) : Int) := by omega
  rw [he]
  rfl

theorem evalBin_mul_i32_ser (a b : Nat) (ha : a < 2147483648)
    (hb : b < 2147483648) (hab : a * b < 2147483648) :
    evalBin .mul (some IntTy.i32) (.int IntTy.i32 a) (.int IntTy.i32 b) =
      .ok (.int IntTy.i32 (a * b)) := by
  have h1 : ¬ (2147483648 ≤ a) := by omega
  have h2 : ¬ (2147483648 ≤ b) := by omega
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, arith, IntTy.inRange, IntTy.minVal,
    IntTy.maxVal, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.i32, h1, h2]
  have hm : ((a : Int) * (b : Int)) % 4294967296 = (a : Int) * (b : Int) :=
    Int.emod_eq_of_lt (Int.mul_nonneg (by omega) (by omega)) (by rw [← Int.natCast_mul]; omega)
  rw [if_pos (by omega), hm]
  have he : ((a : Int) * (b : Int)) = ((a * b : Nat) : Int) := by omega
  rw [he]
  rfl

/-! ### LeafPost packaging and common statement/expression helpers -/

theorem putc_leaf {lc : Locals} {m m0 : Mem} {b nn d c : Nat} {S : Nat → Prop}
    {text : Block} {ab ac : Expr}
    (hf : SerFrame m0 b nn S)
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ ab (.ptr b 0))
    (hac : EvE Gen.prog ⟨lc, m, false⟩ ac (.int IntTy.i8 c))
    (hs : BufState m0 m b nn S text) (hc : c < 256)
    (hn : text.length + 2 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 257 [ab, ac]) .normal
        ⟨lc.upd d r, out, false⟩ ∧
      LeafPost m0 out b nn S text [c.toUInt8] r := by
  obtain ⟨r, out, hS, hp⟩ := putc_call hf ha0 hac hs hc hn
  refine ⟨r, out, hS, ?_⟩
  rcases hp with ⟨hr, hbuf⟩ | ⟨hr, hbuf⟩
  · exact Or.inl ⟨hr, by simpa using hbuf⟩
  · exact Or.inr ⟨hr, text, hbuf⟩

theorem append_leaf {lc : Locals} {m m0 : Mem} {b nn d s off n : Nat} {S : Nat → Prop}
    {text xs : Block} {srcBlk : Block} {ab asrc an : Expr}
    (hf : SerFrame m0 b nn S)
    (ha0 : EvE Gen.prog ⟨lc, m, false⟩ ab (.ptr b 0))
    (ha1 : EvE Gen.prog ⟨lc, m, false⟩ asrc (.ptr s off))
    (ha2 : EvE Gen.prog ⟨lc, m, false⟩ an (.int IntTy.u64 n))
    (hs : BufState m0 m b nn S text) (hsx : S s ∨ s = nn)
    (hnz : n ≠ 0) (hsrc : m s = some srcBlk)
    (hsize : off + n ≤ srcBlk.length) (hxs : (srcBlk.drop off).take n = xs)
    (hn : text.length + n + 1 < 18446744073709551616) :
    ∃ (r : Val) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) 256 [ab, asrc, an]) .normal
        ⟨lc.upd d r, out, false⟩ ∧
      LeafPost m0 out b nn S text xs r := by
  subst xs
  obtain ⟨r, out, hS, hp⟩ := append_call hf ha0 ha1 ha2 hs hsx hnz hsrc hsize rfl hn
  refine ⟨r, out, hS, ?_⟩
  rcases hp with ⟨hr, hbuf⟩ | ⟨hr, hbuf⟩
  · exact Or.inl ⟨hr, hbuf⟩
  · exact Or.inr ⟨hr, text, hbuf⟩

theorem leafPost_zero {m0 m : Mem} {b nn : Nat} {S : Nat → Prop} {cur suffix : Block}
    (hs : BufState m0 m b nn S cur) :
    LeafPost m0 m b nn S cur suffix (.int IntTy.i32 0) :=
  Or.inr ⟨rfl, cur, hs⟩

theorem guardNotOk {lc : Locals} {m : Mem} {k n : Nat}
    (hk : lc k = some (.int IntTy.i32 n)) (hn : n = 0 ∨ n = 1) :
    (n = 1 → ExS Gen.prog ⟨lc, m, false⟩
      (.ite (.un .lnot IntTy.i32 (.var k)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)
      .normal ⟨lc, m, false⟩) ∧
    (n = 0 → ExS Gen.prog ⟨lc, m, false⟩
      (.ite (.un .lnot IntTy.i32 (.var k)) (.ret (some (.const (.int IntTy.i32 0)))) .skip)
      (.ret (some (.int IntTy.i32 0))) ⟨lc, m, false⟩) := by
  constructor
  · intro h; subst n
    have he : EvE Gen.prog ⟨lc, m, false⟩ (.un .lnot IntTy.i32 (.var k)) (.int IntTy.i32 0) := by
      have hv : EvE Gen.prog ⟨lc, m, false⟩ (.var k) (.int IntTy.i32 1) := evVarAt hk
      have := serNotI32 hv
      simpa [boolVal] using this
    exact ExS.ite (bc := false) he (by rfl) ExS.skip
  · intro h; subst n
    have he : EvE Gen.prog ⟨lc, m, false⟩ (.un .lnot IntTy.i32 (.var k)) (.int IntTy.i32 1) := by
      have hv : EvE Gen.prog ⟨lc, m, false⟩ (.var k) (.int IntTy.i32 0) := evVarAt hk
      have := serNotI32 hv
      simpa [boolVal] using this
    exact ExS.ite (bc := true) he (by rfl) (ExS.ret (EvE.const _))

theorem castU64Self {s : State} {e : Expr} {n : Nat} (hn : n < 18446744073709551616)
    (he : EvE Gen.prog s e (.int IntTy.u64 n)) :
    EvE Gen.prog s (.cast IntTy.u64 e) (.int IntTy.u64 n) := by
  refine EvE.cast he ?_
  simp [evalCast, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt hn]

theorem castI32Self {s : State} {e : Expr} {n : Nat} (hn : n < 4294967296)
    (he : EvE Gen.prog s e (.int IntTy.i32 n)) :
    EvE Gen.prog s (.cast IntTy.i32 e) (.int IntTy.i32 n) := by
  refine EvE.cast he ?_
  simp [evalCast, IntTy.i32, IntTy.modulus, IntTy.toInt, IntTy.wrap, Nat.mod_eq_of_lt hn]
  split <;> omega

theorem stepU64Set {lc : Locals} {m : Mem} {k i : Nat}
    (hk : lc k = some (.int IntTy.u64 i)) (hi : i + 1 < 18446744073709551616) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.set k (.cast IntTy.u64
        (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var k)) (.const (.int IntTy.u64 1)))))
      .normal ⟨lc.upd k (.int IntTy.u64 (i + 1)), m, false⟩ := by
  have hv : EvE Gen.prog ⟨lc, m, false⟩ (.var k) (.int IntTy.u64 i) := evVarAt hk
  have hc1 := castU64Self (by omega : i < 18446744073709551616) hv
  have hadd : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .add (some IntTy.u64) (.cast IntTy.u64 (.var k)) (.const (.int IntTy.u64 1)))
      (.int IntTy.u64 (i + 1)) :=
    aevAddU64 hc1 (EvE.const _) (by omega) (by decide) hi
  exact ExS.set (castU64Self hi hadd)

theorem stepI32Set {lc : Locals} {m : Mem} {k i : Nat}
    (hk : lc k = some (.int IntTy.i32 i)) (hi : i + 1 < 2147483648) :
    ExS Gen.prog ⟨lc, m, false⟩
      (.set k (.cast IntTy.i32
        (.bin .add (some IntTy.i32) (.cast IntTy.i32 (.var k)) (.const (.int IntTy.i32 1)))))
      .normal ⟨lc.upd k (.int IntTy.i32 (i + 1)), m, false⟩ := by
  have hv : EvE Gen.prog ⟨lc, m, false⟩ (.var k) (.int IntTy.i32 i) := evVarAt hk
  have hc1 := castI32Self (by omega : i < 4294967296) hv
  have hadd : EvE Gen.prog ⟨lc, m, false⟩
      (.bin .add (some IntTy.i32) (.cast IntTy.i32 (.var k)) (.const (.int IntTy.i32 1)))
      (.int IntTy.i32 (i + 1)) :=
    EvE.bin hc1 (EvE.const _) (evalBin_add_i32_ser i 1 hi)
  exact ExS.set (castI32Self (by omega) hadd)

/-- Field offset `off` from an `EvE` pointer. -/
theorem fldPtr {lc : Locals} {m : Mem} {ro : Bool} {e : Expr} {b o off : Nat}
    {blk : Block} (he : EvE Gen.prog ⟨lc, m, ro⟩ e (.ptr b o))
    (hm : m b = some blk) (ho : o + off ≤ blk.length) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.field e off) (.ptr b (o + off)) := by
  refine EvE.field he ?_
  simp [ptrAddN, hm, ho]

theorem loadI32Fld {lc : Locals} {m : Mem} {ro : Bool} {e : Expr} {b q v : Nat}
    {blk : Block} (he : EvE Gen.prog ⟨lc, m, ro⟩ e (.ptr b q))
    (hm : m b = some blk) (hf : Fld32 blk q v) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.load (.int IntTy.i32) e) (.int IntTy.i32 v) := by
  exact evLoadIntAt lc m ro e b q blk IntTy.i32 4 v he (by rfl) hm hf.1
    (by have := hf.2.2; omega) hf.2.1

theorem loadU32Fld {lc : Locals} {m : Mem} {ro : Bool} {e : Expr} {b q v : Nat}
    {blk : Block} (he : EvE Gen.prog ⟨lc, m, ro⟩ e (.ptr b q))
    (hm : m b = some blk) (hf : Fld32 blk q v) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.load (.int IntTy.u32) e) (.int IntTy.u32 v) := by
  exact evLoadIntAt lc m ro e b q blk IntTy.u32 4 v he (by rfl) hm hf.1
    (by have := hf.2.2; omega) hf.2.1

theorem loadU64Fld {lc : Locals} {m : Mem} {ro : Bool} {e : Expr} {b q v : Nat}
    {blk : Block} (he : EvE Gen.prog ⟨lc, m, ro⟩ e (.ptr b q))
    (hm : m b = some blk) (hf : Fld blk q v) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.load (.int IntTy.u64) e) (.int IntTy.u64 v) :=
  evLoadFld he hm hf

theorem loadI64Fld {lc : Locals} {m : Mem} {ro : Bool} {e : Expr} {b q v : Nat}
    {blk : Block} (he : EvE Gen.prog ⟨lc, m, ro⟩ e (.ptr b q))
    (hm : m b = some blk) (hf : Fld blk q v) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.load (.int IntTy.i64) e) (.int IntTy.i64 v) := by
  refine EvE.load he ?_
  have h8 : q + 8 ≤ blk.length := hf.1
  have hv : v < 256 ^ 8 := by have := hf.2.2; simpa using this
  simp only [load, readBytes, hm, show Ty.size (.int IntTy.i64) = 8 from rfl, h8, ite_true,
    Res.bind_eq, Res.bind_ok]
  rw [hf.2.1, decodeLE_encodeLE, Nat.mod_eq_of_lt hv]
  rfl

theorem loadF64Fld {lc : Locals} {m : Mem} {ro : Bool} {e : Expr} {b q v : Nat}
    {blk : Block} (he : EvE Gen.prog ⟨lc, m, ro⟩ e (.ptr b q))
    (hm : m b = some blk) (hf : Fld blk q v) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.load .f64 e) (.f64 v) := by
  refine EvE.load he ?_
  have h8 : q + 8 ≤ blk.length := hf.1
  have hv : v < 256 ^ 8 := by have := hf.2.2; simpa using this
  simp only [load, readBytes, hm, show Ty.size .f64 = 8 from rfl, h8, ite_true,
    Res.bind_eq, Res.bind_ok]
  rw [hf.2.1, decodeLE_encodeLE, Nat.mod_eq_of_lt hv]
  rfl

theorem loadPtrFld {lc : Locals} {m : Mem} {ro : Bool} {e : Expr} {b q p : Nat}
    {blk : Block} (he : EvE Gen.prog ⟨lc, m, ro⟩ e (.ptr b q))
    (hm : m b = some blk) (hf : Fld blk q p) :
    EvE Gen.prog ⟨lc, m, ro⟩ (.load .ptr e) (ptrUnpack p) := by
  refine EvE.load he ?_
  have h8 : q + 8 ≤ blk.length := hf.1
  have hv : p < 256 ^ 8 := by have := hf.2.2; simpa using this
  simp only [load, readBytes, hm, show Ty.size .ptr = 8 from rfl, h8, ite_true,
    Res.bind_eq, Res.bind_ok]
  rw [hf.2.1, decodeLE_encodeLE, Nat.mod_eq_of_lt hv]
  rfl

theorem ptrUnpack_pack0' {a : Nat} (ha : a < 4294967296) :
    ptrUnpack (ptrPack (.ptr a 0)) = .ptr a 0 := by
  dsimp only [ptrUnpack, ptrPack]
  split
  · rename_i h; omega
  · congr 1 <;> omega

theorem ptrPack_lt_u64' {a : Nat} (ha : a < 4294967296) :
    ptrPack (.ptr a 0) < 18446744073709551616 := by
  have hpa : ptrPack (.ptr a 0) = 1 + a * 4294967296 := by dsimp only [ptrPack]; omega
  omega

/-- Tag comparison `(.cast u32 (load u32 (field vj 0))) == t` with local `vj`. -/
theorem tagEqU32 {lc : Locals} {m : Mem} {ro : Bool} {b o tag t j : Nat} {blk : Block}
    (hj : lc j = some (.ptr b o)) (hm : m b = some blk) (hf : Fld32 blk o tag)
    (ht : t < 4294967296) :
    EvE Gen.prog ⟨lc, m, ro⟩
      (.bin .eq (some IntTy.u32)
        (.cast IntTy.u32 (.load (.int IntTy.u32) (.field (.var j) 0)))
        (.const (.int IntTy.u32 t))) (boolVal (decide (tag = t))) := by
  have hvar : EvE Gen.prog ⟨lc, m, ro⟩ (.var j) (.ptr b o) := EvE.var hj
  have hfield : EvE Gen.prog ⟨lc, m, ro⟩ (.field (.var j) 0) (.ptr b (o + 0)) :=
    fldPtr hvar hm (by have := hf.1; omega)
  have hload : EvE Gen.prog ⟨lc, m, ro⟩ (.load (.int IntTy.u32) (.field (.var j) 0))
      (.int IntTy.u32 tag) := by
    have h := loadU32Fld hfield hm hf
    simpa using h
  have hcast : EvE Gen.prog ⟨lc, m, ro⟩
      (.cast IntTy.u32 (.load (.int IntTy.u32) (.field (.var j) 0))) (.int IntTy.u32 tag) := by
    refine EvE.cast hload ?_
    simp [evalCast, IntTy.u32, IntTy.modulus, Nat.mod_eq_of_lt hf.2.2]
  refine EvE.bin hcast (EvE.const _) ?_
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.u32]

/-! ### GuardOk combinators for the `seq call guard` writer shape -/

/-- Outcome of a guarded writer fragment: either finishes `.normal` (with the
    accumulated text `text ++ okSfx` intact), or already returned `.ret 0` with
    some valid `BufState`. -/
def GuardOk (m0 : Mem) (b nn : Nat) (S : Nat → Prop) (text okSfx : Block)
    (lc : Locals) (m : Mem) (stmt : Stmt) : Prop :=
  (∃ (lcb : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ stmt .normal ⟨lcb, out, false⟩ ∧
      BufState m0 out b nn S (text ++ okSfx)) ∨
  (∃ (lcb : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ stmt (.ret (some (.int IntTy.i32 0))) ⟨lcb, out, false⟩ ∧
      ∃ outText, BufState m0 out b nn S outText)

theorem guardOk_skip {m0 : Mem} {b nn : Nat} {S : Nat → Prop} {text : Block}
    {lc : Locals} {m : Mem} (hs : BufState m0 m b nn S text) :
    GuardOk m0 b nn S text [] lc m .skip :=
  Or.inl ⟨lc, m, ExS.skip, by simpa using hs⟩

theorem evalCast_i8_of_i32_small (c : Nat) (hc : c < 256) :
    evalCast IntTy.i8 (.int IntTy.i32 c) = .ok (.int IntTy.i8 c) := by
  simp [evalCast, IntTy.i8, IntTy.i32, IntTy.modulus, IntTy.wrap, IntTy.toInt,
    Nat.mod_eq_of_lt (by omega : c < 4294967296)]
  omega

theorem evCastI8Const (c : Nat) (hc : c < 256) {s : State} :
    EvE Gen.prog s (.cast IntTy.i8 (.const (.int IntTy.i32 c))) (.int IntTy.i8 c) :=
  EvE.cast (EvE.const _) (evalCast_i8_of_i32_small c hc)

theorem guardOk_call {m0 : Mem} {b nn : Nat} {S : Nat → Prop} {text okSfx : Block}
    {lc : Locals} {m : Mem} {d f : Nat} {args : List Expr} {r : Val} {out : Mem}
    (hcall : ExS Gen.prog ⟨lc, m, false⟩ (.call (some d) f args) .normal
      ⟨lc.upd d r, out, false⟩)
    (hp : LeafPost m0 out b nn S text okSfx r) :
    GuardOk m0 b nn S text okSfx lc m
      (.seq (.call (some d) f args)
        (.ite (.un .lnot IntTy.i32 (.var d))
          (.ret (some (.const (.int IntTy.i32 0)))) .skip)) := by
  rcases hp with ⟨rfl, hbuf⟩ | ⟨rfl, outText, hbuf⟩
  · have hk : (lc.upd d (.int IntTy.i32 1)) d = some (.int IntTy.i32 1) := by simp
    obtain ⟨hN, _⟩ := guardNotOk (m := out) hk (Or.inr (by rfl))
    exact Or.inl ⟨lc.upd d (.int IntTy.i32 1), out,
      ExS.seq hcall (hN rfl), hbuf⟩
  · have hk : (lc.upd d (.int IntTy.i32 0)) d = some (.int IntTy.i32 0) := by simp
    obtain ⟨_, hZ⟩ := guardNotOk (m := out) hk (Or.inl (by rfl))
    exact Or.inr ⟨lc.upd d (.int IntTy.i32 0), out,
      ExS.seq hcall (hZ rfl), outText, hbuf⟩

/-- Guarded `if (cond) call+guard else .skip` statement. -/
theorem guardOk_ite {m0 : Mem} {b nn : Nat} {S : Nat → Prop} {text okSfx : Block}
    {lc : Locals} {m : Mem} {c : Expr} {body : Stmt} {vc : Val} {bc : Bool}
    (hc : EvE Gen.prog ⟨lc, m, false⟩ c vc) (hbc : truthy vc = .ok bc)
    (hbody : bc = true → GuardOk m0 b nn S text okSfx lc m body)
    (hs : BufState m0 m b nn S text) (hok0 : okSfx = [] ∨ bc = true) :
    GuardOk m0 b nn S text okSfx lc m (.ite c body .skip) := by
  subst_vars
  cases bc with
  | true =>
    obtain ⟨lcb, out, hexs, hbuf⟩ | ⟨lcb, out, hexs, outText, hbuf⟩ := hbody rfl
    · exact Or.inl ⟨lcb, out, ExS.ite hc hbc hexs, hbuf⟩
    · exact Or.inr ⟨lcb, out, ExS.ite hc hbc hexs, outText, hbuf⟩
  | false =>
    left
    refine ⟨lc, m, ExS.ite (bc := false) hc hbc ExS.skip, ?_⟩
    rcases hok0 with h | h <;> simp_all

theorem guardOk_seq {m0 : Mem} {b nn : Nat} {S : Nat → Prop} {text sfx1 sfx2 : Block}
    {lc : Locals} {m : Mem} {s1 s2 : Stmt}
    (h1 : GuardOk m0 b nn S text sfx1 lc m s1)
    (h2 : ∀ (lcb : Locals) (out : Mem), BufState m0 out b nn S (text ++ sfx1) →
      GuardOk m0 b nn S (text ++ sfx1) sfx2 lcb out s2) :
    GuardOk m0 b nn S text (sfx1 ++ sfx2) lc m (.seq s1 s2) := by
  rcases h1 with ⟨lcb, out, hexs, hbuf⟩ | ⟨lcb, out, hexs, outText, hbuf⟩
  · rcases h2 lcb out hbuf with ⟨lcb2, out2, hexs2, hbuf2⟩ | ⟨lcb2, out2, hexs2, outText2, hbuf2⟩
    · left
      refine ⟨lcb2, out2, ExS.seq hexs hexs2, ?_⟩
      rw [← List.append_assoc]
      exact hbuf2
    · right
      exact ⟨lcb2, out2, ExS.seq hexs hexs2, outText2, hbuf2⟩
  · right
    exact ⟨lcb, out, ExS.seq_ret hexs, outText, hbuf⟩

theorem guardOk_finish_const1 {m0 : Mem} {b nn : Nat} {S : Nat → Prop} {text okSfx : Block}
    {lc : Locals} {m : Mem} {stmt : Stmt}
    (h : GuardOk m0 b nn S text okSfx lc m stmt) :
    ∃ (r : Val) (lcb : Locals) (out : Mem),
      ExS Gen.prog ⟨lc, m, false⟩ (.seq stmt (.ret (some (.const (.int IntTy.i32 1)))))
        (.ret (some r)) ⟨lcb, out, false⟩ ∧
      LeafPost m0 out b nn S text okSfx r := by
  rcases h with ⟨lcb, out, hexs, hbuf⟩ | ⟨lcb, out, hexs, outText, hbuf⟩
  · exact ⟨.int IntTy.i32 1, lcb, out, ExS.seq hexs (serRetI32Const 1), Or.inl ⟨rfl, hbuf⟩⟩
  · exact ⟨.int IntTy.i32 0, lcb, out, ExS.seq_ret hexs, Or.inr ⟨rfl, outText, hbuf⟩⟩

theorem guardOk_lnot {m0 : Mem} {b nn : Nat} {S : Nat → Prop} {cur : Block}
    {lc : Locals} {m : Mem} {k n : Nat}
    (hs : BufState m0 m b nn S cur)
    (hk : lc k = some (.int IntTy.i32 n)) (hn : n = 0 ∨ n = 1) :
    GuardOk m0 b nn S cur []
      lc m (.ite (.un .lnot IntTy.i32 (.var k))
        (.ret (some (.const (.int IntTy.i32 0)))) .skip) := by
  obtain ⟨hN, hZ⟩ := guardNotOk (m := m) hk hn
  rcases hn with rfl | rfl
  · right
    exact ⟨lc, m, hZ (by rfl), cur, hs⟩
  · left
    exact ⟨lc, m, hN (by rfl), by simpa using hs⟩

end GlTF.C.Proofs
