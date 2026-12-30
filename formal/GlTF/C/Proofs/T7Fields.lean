import GlTF.C.Proofs.T7Record

/-! Typed field rules for the per-object writers. -/
namespace GlTF.C.Proofs.Convert.Record
open GlTF GlTF.C GlTF.Json
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

variable {c : Ctx} {m n ref : Mem} {l : Locals} {fs : Fields} {k : String}
  {ko f : Nat} {s r : Stmt} {e : Expr} {v w : Value} {x y : Val}

def keyE (ko : Nat) := Expr.const (.ptr 4096 ko)
def get (i : Nat) := Expr.field (.var 0) i
def intE (ty : IntTy) (addr : Expr) := Expr.load (.int ty) addr
def zero := Expr.const (.int IntTy.i32 0)
def intStmt (dst ko : Nat) (e : Expr) :=
  Stmt.callS (some (dst+1)) 300 [.var dst,keyE ko,.cast IntTy.i64 e]
def defaultStmt (dst ko f : Nat) (e defE : Expr) :=
  Stmt.callS (some (dst+1)) f [.var dst,keyE ko,e,defE,.var 1]
def strStmt (dst ko : Nat) (e : Expr) :=
  Stmt.callS (some (dst+1)) 310 [.var dst,keyE ko,e]

theorem keyOf {m : Mem} (lit : m 4096 = some Gen.literals)
    (data : (Gen.literals.drop ko).take ((str k).length+1) = str k ++ [0])
    (nz : 0 ∉ str k) (small : (str k).length+1 < 18446744073709551616) (ne : str k ≠ []) :
    Key m 4096 ko (str k) := ⟨⟨_,_,_,rfl,lit,data,nz⟩,by decide,small,ne⟩

theorem keyNow (key : Key m 4096 ko (str k)) (rd : Reads m n) : Key n 4096 ko (str k) :=
  ⟨key.now rd,key.low,key.size,key.ne⟩

def StringAt (orig : Mem) (p : Val) (e : Expr) (s : Bytes) :=
  ∃ a o, Load orig p e (.ptr a o) ∧ StringField orig a o s

theorem stringNow {a o : Nat} {bs : Bytes} (h : StringField m a o bs) (rd : Reads m n) :
    StringField n a o bs := by
  obtain ⟨cell,p,sb,so,buf,rep,low,sl,bytes⟩ := h
  exact ⟨cell,p,sb,so,buf,{rep with
      block := (rd a low (by simp [rep.block])).trans rep.block
      source := {rep.source with
        block := (rd sb sl (by simp [rep.source.block])).trans rep.source.block}},
    low,sl,bytes⟩

theorem strStep {bs : Bytes} (room : c.depth < 65536)
    (key : Key c.orig 4096 ko (str k)) (src : StringAt c.orig c.p e bs)
    (ne : str k ∉ names fs) (len : fs.length ≤ 16) :
    Step c (emitted fs) (strStmt c.dst ko e) (emitted (add fs k (Write.oStr bs))) := by
  obtain ⟨a,o,addr,field⟩ := src
  apply basic ne len
  intro ref m l rd vars h size
  have eq : put (emitted fs) k (Write.oStr bs) = putString (emitted fs) k bs := by
    unfold Write.oStr putString; split <;> rfl
  rw [eq]
  exact h.optionalString room (by omega) (keyNow key rd) (stringNow field rd)
    (EvArgs.cons (EvE.var vars.dest) (EvArgs.cons (EvE.const _)
      (EvArgs.cons (addr (rd.trans h.reads) vars.input) EvArgs.nil)))

theorem intStep {i : Int} (room : c.depth < 65536)
    (key : Key c.orig 4096 ko (str k)) (src : Load c.orig c.p e x)
    (cast : evalCast IntTy.i64 x = .ok (.int IntTy.i64 (IntTy.i64.wrap i)))
    (ne : str k ∉ names fs) (len : fs.length ≤ 16) :
    Step c (emitted fs) (intStmt c.dst ko e) (emitted (add fs k (some (.int i)))) := by
  apply basic ne len
  intro ref m l rd vars h size
  exact h.scalarSet (d := c.d) (args := [.var c.dst,keyE ko,.cast IntTy.i64 e])
    room (keyNow key rd) (by omega) (.int i) (EvArgs.cons (EvE.var vars.dest)
      (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.cast (src (rd.trans h.reads) vars.input) cast)
        EvArgs.nil)))

theorem i32Step {i : Int32} (room : c.depth < 65536)
    (key : Key c.orig 4096 ko (str k)) (src : Load c.orig c.p e (.int IntTy.i32 (wrap32 i)))
    (ne : str k ∉ names fs) (len : fs.length ≤ 16) :
    Step c (emitted fs) (intStmt c.dst ko e) (emitted (add fs k (some (Write.i32 i)))) :=
  intStep room key src (by rw [← toInt_i32_wrap32' i]; rfl) ne len

theorem u64Int (u : UInt64) : IntTy.i64.toInt u.toNat = u.toInt64.toInt := by
  rw [← Int64.toInt_toBitVec,UInt64.toBitVec_toInt64,BitVec.toInt_eq_toNat_cond]
  simp [IntTy.toInt,IntTy.i64,IntTy.modulus]
  split <;> split <;> omega

theorem u64Step {u : UInt64} (room : c.depth < 65536)
    (key : Key c.orig 4096 ko (str k)) (src : Load c.orig c.p e (.int IntTy.u64 u.toNat))
    (ne : str k ∉ names fs) (len : fs.length ≤ 16) :
    Step c (emitted fs) (intStmt c.dst ko e) (emitted (add fs k (some (Write.u64 u)))) := by
  refine intStep (i := u.toInt64.toInt) room key src ?_ ne len
  rw [← u64Int]
  have hu : u.toNat < 18446744073709551616 := u.toNat_lt
  change Res.ok (Val.int IntTy.i64 (u.toNat % 18446744073709551616)) =
    .ok (.int IntTy.i64 (IntTy.i64.wrap (IntTy.i64.toInt u.toNat)))
  simp [IntTy.toInt,IntTy.wrap,IntTy.i64,IntTy.modulus,Nat.mod_eq_of_lt hu]
  split <;> omega

theorem defaultStep {defE : Expr} {eq : Bool} (room : c.depth < 65536)
    (key : Key c.orig 4096 ko (str k)) (src : Load c.orig c.p e x)
    (defVal : ∀ {l m}, EvE Gen.prog ⟨l,m,false⟩ defE y)
    (init : DefaultScalar f x y eq w) (ne : str k ∉ names fs) (len : fs.length ≤ 16) :
    Step c (emitted fs) (defaultStmt c.dst ko f e defE)
      (emitted (add fs k (if eq && !(c.wd != 0) then none else some w))) := by
  apply basic ne len
  intro ref m l rd vars h size
  have eqp : put (emitted fs) k (if eq && !(c.wd != 0) then none else some w) =
      optional (eq && !(c.wd != 0)) (str k) w (emitted fs) := by unfold optional; split <;> rfl
  rw [eqp]
  exact h.defaultSet room (keyNow key rd) (by omega) init (EvArgs.cons (EvE.var vars.dest)
    (EvArgs.cons (EvE.const _) (EvArgs.cons (src (rd.trans h.reads) vars.input)
      (EvArgs.cons defVal (EvArgs.cons (EvE.var vars.wd) EvArgs.nil)))))

theorem offsetStep {u : UInt64} (room : c.depth < 65536)
    (key : Key c.orig 4096 ko (str k)) (src : Load c.orig c.p e (.int IntTy.u64 u.toNat))
    (ne : str k ∉ names fs) (len : fs.length ≤ 16) :
    Step c (emitted fs) (defaultStmt c.dst ko 313 e (.cast IntTy.u64 zero))
      (emitted (add fs k (Write.dU64 u (c.wd != 0)))) := by
  have g := defaultStep (defE := .cast IntTy.u64 zero) room key src
    (fun {_ _} => EvE.cast (EvE.const _) rfl) (.uint64 u.toNat 0 u.toNat_lt (by decide)) ne len
  have eq : u.toNat = 0 ↔ u = 0 := by rw [← UInt64.toNat_inj]; rfl
  rw [u64Int] at g
  simpa [eq,Write.dU64,Write.u64] using g

theorem iDefaultStep {i : Int32} (room : c.depth < 65536)
    (key : Key c.orig 4096 ko (str k)) (src : Load c.orig c.p e (.int IntTy.i32 (wrap32 i)))
    (ne : str k ∉ names fs) (len : fs.length ≤ 16) :
    Step c (emitted fs) (defaultStmt c.dst ko 312 e zero)
      (emitted (add fs k (Write.dInt i 0 (c.wd != 0)))) := by
  have g := defaultStep (defE := zero) room key src (fun {_ _} => EvE.const _)
    (.int (wrap32 i) 0 (w32 i) (by decide)) ne len
  have eq : i.toInt = 0 ↔ i = 0 := by rw [← Int32.toInt_inj]; simp
  simpa [toInt_i32_wrap32',toInt_i32_zero,eq,Write.dInt,Write.i32] using g

theorem boolStep {i : Int32} (room : c.depth < 65536)
    (key : Key c.orig 4096 ko (str k)) (src : Load c.orig c.p e (.int IntTy.i32 (wrap32 i)))
    (ne : str k ∉ names fs) (len : fs.length ≤ 16) :
    Step c (emitted fs) (defaultStmt c.dst ko 316 e zero)
      (emitted (add fs k (Write.dBool i (c.wd != 0)))) := by
  have g := defaultStep (defE := zero) room key src (fun {_ _} => EvE.const _)
    (.bool (wrap32 i) 0 (w32 i) (by decide)) ne len
  have eq : i.toInt = 0 ↔ i = 0 := by rw [← Int32.toInt_inj]; simp
  simpa [toInt_i32_wrap32',toInt_i32_zero,eq,Write.dBool] using g

def whenOk (d : Nat) (test : Expr) (s : Stmt) := Stmt.ite (.land (.var d) test) s .skip

theorem conditional {on : Bool} {val : Option Value}
    (test : Load c.orig c.p e x) (hx : truthy x = .ok on)
    (step : on = true → Step c (emitted fs) s (emitted (add fs k val)))
    (tail : Tail c (emitted (add fs k (if on then val else none))) r v) :
    Tail c (emitted fs) (.seq (whenOk c.d e s) r) v := by
  intro l m ok vars flag state
  refine cont vars ?_ tail
  cases ok with
  | false =>
    refine ⟨false,m,?_,state.1,by simp⟩
    rw [skipFlag flag]
    exact ExS.ite (bc := false) (EvE.land_false (EvE.var flag) rfl) rfl ExS.skip
  | true =>
    have h : Obj c.orig m c.depth c.b (emitted fs) := state.1
    have ev := EvE.land_true (EvE.var flag) rfl (test h.reads vars.input) hx
    cases on with
    | false =>
      refine ⟨true,m,?_,?_⟩
      · rw [skipFlag flag]
        exact ExS.ite (bc := false) ev rfl ExS.skip
      · simpa [add,emitted,List.filterMap] using state
    | true =>
      obtain ⟨_,_,ex,post⟩ := step rfl vars h (state.2 rfl)
      exact ⟨_,_,ExS.ite (bc := true) ev rfl ex,post⟩

end GlTF.C.Proofs.Convert.Record
