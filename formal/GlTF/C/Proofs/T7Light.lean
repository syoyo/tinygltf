import GlTF.C.Proofs.T7Camera
import GlTF.C.Proofs.T7Bounds

/-! Punctual lights, including the color comparison and optional spot cone. -/
namespace GlTF.C.Proofs.Convert.Record
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

variable {m : Mem} {p : Val} {b depth fuel wd : Nat} {c : Ctx} {fs : Fields}
  {l : Locals} {r : Stmt} {w : Value} {x y z : F64}

def elemAt (base : Expr) (i : Nat) := Expr.index base (.const (.int IntTy.i32 i)) 8
def differs (base : Expr) (i : Nat) (d : F64) :=
  Expr.bin .ne none (realE (elemAt base i)) (.const (.f64 d.bits.toNat))

theorem diffLoad {base : Expr} {i : Nat} (d : F64)
    (a : realAt m p (elemAt base i) x) :
    Load m p (differs base i d) (boolVal (!x.eq d)) := by
  intro n l rd hp
  refine EvE.bin (a rd hp) (.const _) ?_
  change binF64 .ne x.bits.toNat d.bits.toNat = _
  simp [binF64,f64IsNaN_bits,f64Key_bits,F64.eq,Bool.not_and,Bool.or_assoc]

theorem orLoad {e f : Expr} {a b : Bool} (h : Load m p e (boolVal a)) (g : Load m p f (boolVal b)) :
    Load m p (.lor e f) (boolVal (a || b)) := by
  intro n l rd hp
  cases a with
  | true => exact EvE.lor_true (h rd hp) rfl
  | false => exact EvE.lor_false (h rd hp) rfl (g rd hp) (truthy_boolVal b)

def tripleTest (base : Expr) (d : F64) :=
  Expr.lor (.lor (differs base 0 d) (differs base 1 d)) (differs base 2 d)

def countE (i : Nat) := Expr.cast IntTy.u32 (.const (.int IntTy.i32 i))

structure Triple (m : Mem) (p : Val) (base : Expr) (xs : List F64) : Prop where
  data : Doubles m p base (countE 3) xs
  values : ∃ x y z, xs = [x,y,z] ∧ realAt m p (elemAt base 0) x ∧
    realAt m p (elemAt base 1) y ∧ realAt m p (elemAt base 2) z

theorem vectorTail {base expr : Expr} {k : String} {ko : Nat} {xs ds : List F64}
    (room : c.depth+1 < 65536) (key : key c.orig ko k)
    (src : Doubles c.orig c.p base (countE xs.length) xs)
    (ne : str k ∉ names fs) (len : fs.length ≤ 16)
    (tail : Tail c (emitted (add fs k (Write.dNums xs ds (c.wd != 0)))) r w)
    (on : Bool) (test : Load c.orig c.p expr (boolVal on))
    (eq : Write.dNums xs ds (c.wd != 0) = (if (on || (c.wd != 0)) then Write.oNums xs else none)) :
    Tail c (emitted fs) (.seq (whenOk c.d (.lor expr (.var 1))
      (.callS (some c.d) 320 [.var c.dst,keyE ko,base,countE xs.length])) r) w := by
  rw [eq] at tail
  intro l m ok vars flag state
  refine cont vars ?_ tail
  cases ok with
  | false =>
    refine ⟨false,m,?_,state.1,by simp⟩
    rw [skipFlag flag]
    exact ExS.ite (bc := false) (.land_false (.var flag) rfl) rfl ExS.skip
  | true =>
    have h : Obj c.orig m c.depth c.b (emitted fs) := state.1
    have ev : EvE Gen.prog ⟨l,m,false⟩ (.lor expr (.var 1))
        (boolVal (on || (c.wd != 0))) := by
      have t : EvE Gen.prog ⟨l,m,false⟩ expr (boolVal on) := test h.reads vars.input
      cases ho : on with
      | true => rw [ho] at t; exact EvE.lor_true t rfl
      | false => rw [ho] at t; exact EvE.lor_false t rfl (.var vars.wd) rfl
    have guard := EvE.land_true (.var flag) rfl ev (truthy_boolVal _)
    cases e : (on || (c.wd != 0)) with
    | false =>
      rw [e] at guard
      refine ⟨true,m,?_,?_⟩
      · rw [skipFlag flag]
        exact ExS.ite (bc := false) guard rfl ExS.skip
      · simpa [add,emitted] using state
    | true =>
      rw [e] at guard
      obtain ⟨ok,out,run,post⟩ := numbersStep room key src ne len vars h (state.2 rfl)
      exact ⟨ok,out,ExS.ite (bc := true) guard rfl run,post⟩

theorem tripleTail {base : Expr} {k : String} {ko : Nat} {xs : List F64}
    (d : F64) (room : c.depth+1 < 65536) (key : key c.orig ko k)
    (src : Triple c.orig c.p base xs)
    (ne : str k ∉ names fs) (len : fs.length ≤ 16)
    (tail : Tail c (emitted (add fs k (Write.dNums xs [d,d,d] (c.wd != 0)))) r w) :
    Tail c (emitted fs) (.seq (whenOk c.d (.lor (tripleTest base d) (.var 1))
      (.callS (some c.d) 320 [.var c.dst,keyE ko,base,countE 3])) r) w := by
  obtain ⟨x,y,z,rfl,a,b,g⟩ := src.values
  let on := (!x.eq d || !y.eq d || !z.eq d)
  have test : Load c.orig c.p (tripleTest base d) (boolVal on) := orLoad (orLoad (diffLoad d a) (diffLoad d b)) (diffLoad d g)
  have eq : Write.dNums [x,y,z] [d,d,d] (c.wd != 0) =
      (if (on || (c.wd != 0)) then Write.oNums [x,y,z] else none) := by
    have rule (a b g wd : Bool) (v : Option Value) :
        (if (a && (b && (g && true))) = true ∧ wd = false then none else v) =
        (if (!a || !b || !g || wd) then v else none) := by
      cases a <;> cases b <;> cases g <;> cases wd <;> rfl
    exact rule (x.eq d) (y.eq d) (z.eq d) (c.wd != 0) _
  exact vectorTail room key src.data ne len tail on test eq

namespace Light
variable {v : Write.WLight}

structure Source (m : Mem) (p : Val) (fuel : Nat) (v : Write.WLight) : Prop where
  name : StringAt m p (get 0) v.name
  type : Discriminator m p (get 48) v.type
  intensity : realAt m p (get 40) v.intensity
  range : realAt m p (get 64) v.range
  color : Triple m p (get 16) v.color
  spot : v.type = str "spot" → ∀ {n}, Reads m n → Spot.Source n p fuel v.spot
  ext : ExtAt m p fuel (get 160) v.ext

theorem spotTail {t : Nat} (slot : c.tmp = some t) (src : Source c.orig c.p fuel v)
    (lit : c.orig 4096 = some Gen.literals) (room : c.depth+fuel+3 ≤ 65536)
    (ne : str "spot" ∉ names fs) (size : fs.length ≤ 16)
    (tail : Tail c (emitted (add fs "spot" (if v.type = str "spot" then
      some (Spot.doc v.spot (c.wd != 0)) else none))) r w) :
    Tail c (emitted fs) (.seq (.ite (isType c.d (get 48) 67)
      (.seq (build c.d 363) (guarded c.d (take c.dst 67))) .skip) r) w := by
  intro l m ok vars flag state
  refine cont vars ?_ tail
  cases ok with
  | false =>
    refine ⟨false,m,?_,state.1,by simp⟩
    rw [skipFlag flag]
    exact ExS.ite (bc := false) (.land_false (.land_false (.var flag) rfl) rfl) rfl ExS.skip
  | true =>
    have h : Obj c.orig m c.depth c.b (emitted fs) := state.1
    have test := typeTest (ko := 67) (cs := str "spot") src.type lit h.reads vars.input flag
      rfl rfl (by decide) (by decide) (by decide)
    by_cases eq : v.type = str "spot"
    · rw [decide_eq_true eq] at test
      have key : key c.orig 67 "spot" := by apply keyOf lit <;> first | rfl | decide
      have child : Child c 363 (Spot.doc v.spot (c.wd != 0)) := by
        intro n _ _ _ _ rd st cell ev
        exact Spot.call_spot (src.spot eq rd)
          ((rd 4096 (by decide) (by simp [lit])).trans lit) st room cell ev
      obtain ⟨z,out,run,post⟩ := childStep slot key ne size child vars h (state.2 rfl)
      rw [ite_eq_left eq]
      exact ⟨z,out,ExS.ite (bc := true) test rfl run,post⟩
    rw [decide_eq_false eq] at test
    refine ⟨true,m,?_,?_⟩
    · rw [skipFlag flag]
      exact ExS.ite (bc := false) test rfl ExS.skip
    · simpa [eq,add,emitted] using state

theorem run (src : Source m p fuel v) (lit : m 4096 = some Gen.literals)
    (st : StackPrefix m depth) (room : depth+fuel+4 ≤ 65536) (cell : Cell m b) (wd : Nat) :
    Result m b (frameLocals [0,1,2] [p,.int IntTy.i32 wd,.ptr b 0])
      Gen.tg3__serialize_light.body (Write.wLight (wd != 0) v) := by
  let c := withSlot m p b depth wd
  have cap : c.depth < 65536 := by simp [c,withSlot]; omega
  have room' : c.depth+fuel+3 ≤ 65536 := by simp [c,withSlot]; omega
  have keys := Keys.ofLiterals lit
  have ki : key m 6000 "intensity" := by apply keyOf lit <;> first | rfl | decide
  have kr : key m 6010 "range" := by apply keyOf lit <;> first | rfl | decide
  have kc : key m 6016 "color" := by apply keyOf lit <;> first | rfl | decide
  refine startSlot st (by omega) cell (strStep (c := c) (fs := []) cap keys.name src.name
    (by decide) (by decide)) ?_
  refine thenStep (requiredStep cap keys.type src.type.field (by recordKeys) (by recordSize)) ?_
  refine thenStep (realDefault F64.one cap ki src.intensity (by recordKeys) (by recordSize)) ?_
  refine thenStep (realDefault F64.zero cap kr src.range (by recordKeys) (by recordSize)) ?_
  refine tripleTail F64.one (by simp [withSlot]; omega) kc src.color (by recordKeys) (by recordSize) ?_
  refine spotTail (t := stackSlot depth) rfl src lit room' (by recordKeys) (by recordSize) ?_
  exact extras (Nat.ne_of_lt cell.2.1) room' keys.ext src.ext
    (by recordSize) (by recordKeys) (by recordKeys) (by recordKeys)

theorem call_light {args : List Expr} {d : Nat}
    (src : Source m p fuel v) (lit : m 4096 = some Gen.literals) (st : StackPrefix m depth)
    (room : depth+fuel+4 ≤ 65536) (cell : Cell m b)
    (ev : EvArgs Gen.prog ⟨l,m,false⟩ args [p,.int IntTy.i32 wd,.ptr b 0]) :
    Called m depth b l d 364 args (Write.wLight (wd != 0) v) :=
  call (fn := Gen.tg3__serialize_light) st cell ev rfl rfl (run src lit st room cell wd)

end Light
end GlTF.C.Proofs.Convert.Record
