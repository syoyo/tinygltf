import GlTF.C.Proofs.T7DataUri
import GlTF.C.Proofs.T7WriterKeys

/-! The embedded URI writer (339) borrows its temporary string across
    the JSON setter and frees it on either return path. -/
namespace GlTF.C.Proofs.Convert.Record.Uri
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

variable {ref m n : Mem} {depth b u : Nat} {es : Entries} {ok : Bool} {buf : Block}

theorem stackTransport (st : StackPrefix m depth)
    (fr : ∀ x, stackBlockBase ≤ x → x ≠ allocMetaBlockId → n x = m x) : StackPrefix n depth := by
  have same (i) (hi : i < 65536) := fr _ (stackSlot_bounds hi).1 (Nat.ne_of_lt (stackSlot_bounds hi).2.2)
  exact ⟨st.bound,fun i hi => by rw [same i (Nat.lt_of_lt_of_le hi st.bound)]; exact st.used i hi,
    fun i ge lt => by rw [same i lt]; exact st.free i ge lt⟩

theorem borrow (h : Obj ref m depth b es) (fresh : Fresh m u) (dst : n u = some buf)
    (fr : ∀ x, x ≠ u → x ≠ allocMetaBlockId → n x = m x) :
    Obj (ref.upd u buf) n depth b es := by
  obtain ⟨ids,tree⟩ := h.tree
  have ne (x) (hx : x ∈ ids) : x ≠ u := by
    intro eq
    have live := tree.val.ids_live x hx
    rw [eq,fresh.2] at live
    contradiction
  have ub := fresh.1
  have hb := h.high
  refine ⟨stackTransport h.stack (fun x hi => fr x (by omega)),hb,
    ⟨ids,tree.val.congr (fr b (by omega) (valAt_meta' tree.val))
      (fun x hx => fr x (ne x hx) (lowMeta (tree.fresh x hx).1)),
      fun x hx => ⟨(tree.fresh x hx).1,by rw [Mem.upd_ne _ _ (ne x hx)]; exact (tree.fresh x hx).2⟩⟩,?_⟩
  intro x live xb _ xm
  by_cases e : x = u
  · simp [e,dst]
  rw [Mem.upd_ne _ _ e] at live ⊢
  exact (fr x e xm).trans (h.frame x live xb xb xm)

theorem release (hb : stackBlockBase ≤ b) (fresh : Fresh ref u)
    (post : Done (ref.upd u buf) n depth b es ok) :
    n u = some buf ∧ Done ref (n.erase u) depth b es ok := by
  have low := fresh.1
  have bu : b ≠ u := by omega
  have free (fr : Preserved (ref.upd u buf) n b b) :
      n u = some buf ∧ Preserved ref (n.erase u) b b := by
    refine ⟨by simpa using fr u (by simp) bu.symm bu.symm (lowMeta low),?_⟩
    intro x live xb _ xm
    have xu : x ≠ u := by intro e; rw [e,fresh.2] at live; contradiction
    simpa [Mem.erase,xu] using fr x (by simp [xu,live]) xb xb xm
  have root : n.erase u b = n b := by simp [Mem.erase,bu]
  have keep {x} (hx : Fresh (ref.upd u buf) x) : n.erase u x = n x ∧ Fresh ref x := by
    have xu : x ≠ u := by intro e; have := hx.2; simp [e] at this
    exact ⟨by simp [Mem.erase,xu],hx.1,by simpa [xu] using hx.2⟩
  cases ok with
  | true =>
    change Obj _ _ _ _ _ at post
    obtain ⟨ids,tree⟩ := post.tree
    obtain ⟨live,fr⟩ := free post.frame
    exact ⟨live,stackTransport post.stack (fun x hi _ => by simp [Mem.erase,show x ≠ u by omega]),
      hb,⟨ids,tree.val.congr root (fun x hx => (keep (tree.fresh x hx)).1),
        fun x hx => (keep (tree.fresh x hx)).2⟩,fr⟩
  | false =>
    change Failed _ _ _ _ at post
    obtain ⟨⟨v,ids,val,owned⟩,fr⟩ := post
    exact ⟨(free fr).1,⟨v,ids,vfree_ValW_frame val
      ⟨fun blk e => ⟨blk,root.trans e,rfl,rfl⟩,fun x hx => (keep (owned x hx)).1⟩,
        fun x hx => (keep (owned x hx)).2⟩,(free fr).2⟩

theorem embedded {ib io : Nat} {bs : Bytes} {l : Locals} {args : List Expr} {d : Nat}
    (h : Obj ref m depth b es) (room : depth < 65536) (lit : ref 4096 = some Gen.literals)
    (size : es.length ≤ 16) (src : Slice m ib io bs) (small : bs.length < 4611686018427387904)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [.ptr b 0,.ptr ib io,.int IntTy.u64 bs.length]) :
    ∃ z out, ExS Gen.prog ⟨l,m,false⟩ (.callS (some d) 339 args) .normal
      ⟨l.upd d (status z),out,false⟩ ∧ Done ref out depth b (Write.setKey (str "uri") (.string (bytes bs)) es) z := by
  let lc := frameLocals [0,1,2] [.ptr b 0,.ptr ib io,.int IntTy.u64 bs.length]
  let l4 := (lc.upd 3 (.int IntTy.u64 (count bs))).upd 4 (.int IntTy.u64 37)
  have length := evEncodedLength 2 lc m false _ rfl small
  obtain ⟨_,mid,p,body,made⟩ := makeUri ((h.reads _ (by decide) (by simp [lit])).trans lit) src small
  have call := ExS.call_dst (s := ⟨l4,m,false⟩) (d := 5) (f := 338) (fn := Gen.tg3__make_buffer_uri)
    (args := [.var 1,.var 2,.var 3]) (vs := [.ptr ib io,.int IntTy.u64 bs.length,.int IntTy.u64 (count bs)])
    (.cons (.var rfl) (.cons (.var rfl) (.cons (.var rfl) .nil))) rfl rfl body
  rcases made with ⟨rfl,fr⟩ | ⟨u,rfl,fresh,dst,fr⟩
  · have bad : Failed ref mid b b := by
      obtain ⟨_,tree⟩ := h.tree
      refine ⟨(Tree.mk (orig := ref) (tree.val.congr (fr b (valAt_meta' tree.val))
        (fun x hx => fr x (lowMeta (tree.fresh x hx).1))) tree.fresh).dispose,?_⟩
      exact fun x live xb _ xm => (fr x xm).trans (h.frame x live xb xb xm)
    exact ⟨false,_,ExS.callS_dst (fn := Gen.tg3__serialize_embedded_uri) ev rfl rfl
      (ExS.seq (ExS.set length) (ExS.seq (ExS.set evPlen) (ExS.seq call
        (ExS.seq_ret (ExS.ite (bc := true) (evLnotNull (.var rfl)) rfl (ExS.ret (.const _))))))),
      Done.restore (ok := false) h.stack (Nat.le_refl _) h.live h.frame bad⟩
  · let l5 := l4.upd 5 (.ptr u 0)
    have unused := h.frame.lift h.high h.high fresh
    have nu : 4096 ≠ u := by intro e; rw [e,unused.2] at lit; contradiction
    have keys := Keys.ofLiterals (m := ref.upd u (bytes bs ++ [0])) (by simp [nu,lit])
    have len : (bytes bs).length = 37 + count bs := by simp [bytes,prefixLen,b64Encode_length,count]
    have cap : (bytes bs).length+1 < 18446744073709551616 := by rw [len]; unfold count; omega
    have slice : Slice (ref.upd u (bytes bs ++ [0])) u 0 (bytes bs) :=
      ⟨⟨bytes bs ++ [0],by simp,by simp,by simp⟩,fresh.1,cap⟩
    have add : EvE Gen.prog ⟨l5,mid,false⟩ (plus (.var 4) (.var 3)) (.int IntTy.u64 (bytes bs).length) := by
      rw [len] at cap ⊢
      exact .bin (.var rfl) (.var rfl) (evalBinAddU64NZ _ _ (by decide) (by omega) (by omega))
    obtain ⟨z,out,set,done⟩ := (borrow h fresh dst fr).stringSet (lc := l5) (d := 6)
      (args := [.var 0,keyE 4719,.var 5,plus (.var 4) (.var 3)]) room keys.uri (by omega) slice
      (.cons (.var rfl) (.cons (.const _) (.cons (.var rfl) (.cons add .nil))))
    obtain ⟨live,post⟩ := release h.high unused done
    exact ⟨z,_,ExS.callS_dst (fn := Gen.tg3__serialize_embedded_uri) ev rfl rfl
      (ExS.seq (ExS.set length) (ExS.seq (ExS.set evPlen) (ExS.seq call
        (ExS.seq (ExS.ite (bc := false) (evLnotPtr (EvE.var (v := .ptr u 0) rfl)) rfl ExS.skip)
          (ExS.seq set (ExS.seq (ExS.freeAny (.var rfl) rfl (lowMeta fresh.1) live)
            (ExS.ret (EvE.var (by simp))))))))),
      Done.restore h.stack (Nat.le_refl _) h.live h.frame post⟩

end GlTF.C.Proofs.Convert.Record.Uri
