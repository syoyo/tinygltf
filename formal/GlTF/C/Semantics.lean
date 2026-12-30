/-
  MiniC: a small, executable operational semantics for the C subset used by
  the tinygltf "verified core" functions.

  The C source is translated mechanically by `formal/tools/c2lean.py` from
  clang's fully type-annotated AST (`-ast-dump=json`), so every implicit
  conversion (integer promotion, usual arithmetic conversion, lvalue-to-
  rvalue) is explicit in the input to this semantics.

  Scope (anything else is rejected by the translator):
  * integer types of width 8/16/32/64, signed and unsigned; `double`
    (as IEEE bit patterns: comparisons and
    conversions from and to integers, no arithmetic); pointers to objects;
    structs/arrays through computed byte offsets (from clang's record layout)
  * locals whose address is never taken (they live in a register file)
  * `if`, `while`, `for` (desugared), `break`, `continue`, `return`,
    calls to other translated functions
  * no `goto`, varargs (except the diagnostic sink), function pointers,
    `malloc`, libc calls

  Undefined behaviour is explicit: every operation that is UB in ISO C11
  (signed overflow, division by zero, oversized shifts, out-of-bounds or
  out-of-object memory access, pointer arithmetic leaving an object, reading
  an uninitialised local) yields `Res.ub`.

  Memory: a heap of blocks, each a list of bytes. Loads/stores are
  little-endian (all targets tinygltf supports). Strict aliasing and
  alignment are not modelled: the verified functions only access objects
  through their declared types.
-/
namespace GlTF.C

/-! ## Types and values -/

structure IntTy where
  width : Nat
  signed : Bool
  deriving DecidableEq, Repr

namespace IntTy
def i8 : IntTy := ⟨8, true⟩
def u8 : IntTy := ⟨8, false⟩
def i16 : IntTy := ⟨16, true⟩
def u16 : IntTy := ⟨16, false⟩
def i32 : IntTy := ⟨32, true⟩
def u32 : IntTy := ⟨32, false⟩
def i64 : IntTy := ⟨64, true⟩
def u64 : IntTy := ⟨64, false⟩

def modulus (t : IntTy) : Nat := 2 ^ t.width
def bytes (t : IntTy) : Nat := t.width / 8

/-- Mathematical value of a representation `n < 2^w`. -/
def toInt (t : IntTy) (n : Nat) : Int :=
  if t.signed ∧ n ≥ 2 ^ (t.width - 1) then (n : Int) - (t.modulus : Int) else n

def minVal (t : IntTy) : Int := if t.signed then -((2 : Int) ^ (t.width - 1)) else 0
def maxVal (t : IntTy) : Int :=
  if t.signed then (2 : Int) ^ (t.width - 1) - 1 else (t.modulus : Int) - 1

/-- Two's-complement wrap of an integer into the representation range. -/
def wrap (t : IntTy) (z : Int) : Nat := (z % (t.modulus : Int)).toNat

def inRange (t : IntTy) (z : Int) : Bool := decide (t.minVal ≤ z) && decide (z ≤ t.maxVal)
end IntTy

inductive Ty where
  | int (t : IntTy)
  | f64
  | ptr
  deriving DecidableEq, Repr

def Ty.size : Ty → Nat
  | .int t => t.bytes
  | .f64 => 8
  | .ptr => 8

inductive Val where
  /-- Integer of type `t`, representation `n < 2^t.width`. -/
  | int (t : IntTy) (n : Nat)
  /-- IEEE-754 binary64 bit pattern. -/
  | f64 (bits : Nat)
  /-- Pointer into block `b` at byte offset `o`. -/
  | ptr (b : Nat) (o : Nat)
  /-- The null pointer. -/
  | null
  deriving DecidableEq, Repr

/-! ## Results -/

inductive Res (α : Type) where
  | ok (a : α)
  /-- Undefined behaviour. -/
  | ub
  /-- Fuel exhausted (non-termination is excluded by exhibiting fuel). -/
  | timeout
  deriving Repr

namespace Res
def bind {α β} : Res α → (α → Res β) → Res β
  | .ok a, f => f a
  | .ub, _ => .ub
  | .timeout, _ => .timeout

instance : Monad Res where
  pure := .ok
  bind := bind

@[simp] theorem bind_ok {α β} (a : α) (f : α → Res β) : bind (.ok a) f = f a := rfl
@[simp] theorem bind_ub {α β} (f : α → Res β) : bind (.ub : Res α) f = .ub := rfl
@[simp] theorem bind_timeout {α β} (f : α → Res β) : bind (.timeout : Res α) f = .timeout := rfl
@[simp] theorem bind_eq {α β} (x : Res α) (f : α → Res β) : x >>= f = bind x f := rfl
@[simp] theorem pure_eq {α} (a : α) : (pure a : Res α) = .ok a := rfl
end Res

def guard (c : Bool) : Res Unit := if c then .ok () else .ub

/-! ## Memory -/

abbrev Block := List UInt8
abbrev Mem := Nat → Option Block

def Mem.upd (m : Mem) (b : Nat) (blk : Block) : Mem :=
  fun b' => if b' = b then some blk else m b'

/-- Remove block `b` (it becomes dead). -/
def Mem.erase (m : Mem) (b : Nat) : Mem :=
  fun b' => if b' = b then none else m b'

def decodeLE : List UInt8 → Nat
  | [] => 0
  | x :: xs => x.toNat + 256 * decodeLE xs

def encodeLE : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => (n % 256).toUInt8 :: encodeLE k (n / 256)

/-- Read `n` bytes at `[o, o+n)` of block `b`. -/
def readBytes (m : Mem) (b o n : Nat) : Res (List UInt8) :=
  match m b with
  | none => .ub
  | some blk => if o + n ≤ blk.length then .ok ((blk.drop o).take n) else .ub

def writeBytes (m : Mem) (b o : Nat) (bs : List UInt8) : Res Mem :=
  match m b with
  | none => .ub
  | some blk =>
    if o + bs.length ≤ blk.length then
      .ok (m.upd b (blk.take o ++ bs ++ blk.drop (o + bs.length)))
    else .ub

/-- Pointers stored in memory are represented by the pair (block, offset)
    packed into 8 bytes; `0` is the null pointer. This is a modelling
    convention: the verified core never round-trips pointers through integer
    representation, it only stores and reloads them. -/
def ptrPack (p : Val) : Nat :=
  match p with
  | .ptr b o => 1 + b * 4294967296 + o
  | _ => 0

def ptrUnpack (v : Nat) : Val :=
  if v = 0 then .null else .ptr ((v - 1) / 4294967296) ((v - 1) % 4294967296)

def load (m : Mem) (ty : Ty) (p : Val) : Res Val :=
  match p with
  | .ptr b o => do
    let bs ← readBytes m b o ty.size
    match ty with
    | .int t => pure (.int t (decodeLE bs))
    | .f64 => pure (.f64 (decodeLE bs))
    | .ptr => pure (ptrUnpack (decodeLE bs))
  | _ => .ub

/-- `memcpy` on memory: UB unless both ranges are in bounds and disjoint. -/
def memcpyMem (m : Mem) (pd ps : Val) (n : Nat) : Res Mem :=
  match pd, ps with
  | .ptr bd od, .ptr bs os =>
    if bd = bs ∧ od < os + n ∧ os < od + n then .ub
    else match readBytes m bs os n with
      | .ok bytes => writeBytes m bd od bytes
      | _ => .ub
  | _, _ => .ub

def store (m : Mem) (ty : Ty) (p v : Val) : Res Mem :=
  match p, ty, v with
  | .ptr b o, .int t, .int t' n => if t = t' then writeBytes m b o (encodeLE t.bytes n) else .ub
  | .ptr b o, .f64, .f64 n => writeBytes m b o (encodeLE 8 n)
  | .ptr b o, .ptr, p => writeBytes m b o (encodeLE 8 (ptrPack p))
  | _, _, _ => .ub

/-! ## Syntax -/

inductive BinOp where
  | add | sub | mul | div | mod | shl | shr | band | bor | bxor
  | lt | le | gt | ge | eq | ne
  deriving DecidableEq, Repr

inductive UnOp where
  | neg | bnot | lnot
  deriving DecidableEq, Repr

inductive Expr where
  | const (v : Val)
  /-- Read a local variable (register). -/
  | var (id : Nat)
  /-- Load an object of type `ty` from the address computed by `addr`. -/
  | load (ty : Ty) (addr : Expr)
  /-- `base + idx * elem` (pointer arithmetic / array subscript address). -/
  | index (base : Expr) (idx : Expr) (elem : Nat)
  /-- `&base->field`: byte offset of a member. -/
  | field (base : Expr) (off : Nat)
  /-- Arithmetic on operands of integer type `t` (or comparisons of `f64`
      when `t` is `none`); comparisons yield `int`. -/
  | bin (op : BinOp) (t : Option IntTy) (a b : Expr)
  | un (op : UnOp) (t : IntTy) (a : Expr)
  /-- Integer conversion to `t`. -/
  | cast (t : IntTy) (a : Expr)
  /-- `a && b`, `a || b` (short-circuit), `c ? a : b`. -/
  | land (a b : Expr)
  | lor (a b : Expr)
  | cond (c a b : Expr)
  | call (f : Nat) (args : List Expr)
  /-- C `memcmp(p, q, n)`: first differing byte pair, or 0. -/
  | memcmp (p q n : Expr)
  /-- C `strlen(p)`: number of bytes before the first NUL. -/
  | strlen (p : Expr)
  /-- Reinterpret the low 64 bits of a `u64` as an IEEE binary64. -/
  | f64FromBits (a : Expr)
  /-- Reinterpret an IEEE binary64 as its exact `u64` bit pattern. -/
  | f64ToBits (a : Expr)
  /-- Integer to `double` conversion (round to nearest, ties to even). -/
  | f64OfInt (a : Expr)
  /-- `double` to integer conversion: truncation toward zero, UB when the
      truncated value is not representable (C11 6.3.1.4p1). -/
  | f64ToInt (t : IntTy) (a : Expr)
  deriving Repr, Inhabited

/-- The callbacks of the caller. `ExtCall.stream` has the size of the element. -/
inductive ExtCall where
  | readFile
  | freeFile
  | stream (size : Nat)
  /-- Fresh local struct/array scratch block of `size` zero bytes. Blocks are
      taken from the first unused id at or above `stackBlockBase` (outside
      the `< 2^32` heap allocator id space and below every 4 GiB-aligned
      heap block boundary issue: block ids are unbounded Nats, pointers keep
      offsets `< 2^32`). Allocator metadata and heap budget are untouched. -/
  | stack (size : Nat)
  /-- `tg3json__dtoa_c(value, buf)`: copy the token bytes for binary64 bits
      `value` from the oracle block `dtoaBlockId` into `buf` and return the
      end pointer `buf + n`. `extStep` only checks mechanics (bounds,
      record lookup); caller theorems assume oracle tokens satisfy
      `FmtOk`. -/
  | dtoa
  deriving DecidableEq, Repr, Inhabited

inductive Stmt where
  | skip
  | set (id : Nat) (e : Expr)
  | store (ty : Ty) (addr : Expr) (e : Expr)
  | eval (e : Expr)
  /-- Statement-level call; may write memory; result optionally assigned. -/
  | call (dst : Option Nat) (f : Nat) (args : List Expr)
  /-- Statement-level call whose callee uses local stack blocks.  On return,
      blocks newly allocated above `stackBlockBase` are released, while
      caller-owned stack blocks keep their updated contents. -/
  | callS (dst : Option Nat) (f : Nat) (args : List Expr)
  /-- Allocate `size` bytes through the abstract allocator model.
      The allocator metadata block is a reserved block; absence of a valid
      metadata block means allocation failure (null result). -/
  | alloc (dst : Option Nat) (size : Expr)
  /-- External diagnostic sink (`tg3__error_push`/`tg3__error_pushf`).
      The arguments are evaluated (any UB in them is UB here), the call is
      only allowed in a writable context, the arguments must fit the C
      function, with the caller's error stack or null as the first
      (`sinkOk`), and it has no effect on this
      state. Its real effect is on the error stack: `GlTF/C/Push.lean` runs
      the C functions behind it, and `ErrLink` proves that they succeed at
      every push. -/
  | sink (args : List Expr)
  /-- Call a callback of the caller: `fs.read_file`, `fs.free_file` or one of
      the stream callbacks. `extStep` states the contract: what the callback
      must be given (anything else is UB here, so a proof that the parser has
      no UB is a proof that it keeps its side), and what it may do. -/
  | ext (k : ExtCall) (dst : Option Nat) (args : List Expr)
  /-- Release a block through the allocator callback (`arena->alloc.free`).
      `p` must be the start `(b, 0)` of a live block other than the
      allocator metadata, and `size` must equal that block's length (the
      size the callback receives).  Anything else is UB; afterwards the
      block is gone, so any later access to it is UB. -/
  | free (p : Expr) (size : Expr)
  /-- Release a block through the allocator callback without a size argument
      (`free(ptr)` semantics): `p` is null (no-op) or the start `(b, 0)` of a
      live block other than the allocator metadata; afterwards the block is
      gone. -/
  | freeAny (p : Expr)
  /-- C `memcpy(dst, src, n)`: both ranges in bounds, not overlapping
      (overlap is UB in C), writable context. -/
  | memcpy (dst src n : Expr)
  | seq (a b : Stmt)
  | ite (c : Expr) (a b : Stmt)
  /-- `loop body`: runs `body` until `break`/`return`; `continue` re-enters.
      `while (c) s` is `loop (if c then s else break)`; `for` adds the step. -/
  | loop (body : Stmt) (step : Stmt)
  | brk
  | cont
  | ret (e : Option Expr)
  deriving Repr, Inhabited

structure Func where
  params : List Nat
  body : Stmt
  deriving Repr, Inhabited

abbrev Prog := Nat → Option Func

/-! ## Evaluation -/

abbrev Locals := Nat → Option Val

def Locals.upd (l : Locals) (i : Nat) (v : Val) : Locals :=
  fun j => if j = i then some v else l j

/-- Locals of a fresh call frame: parameters bound to the argument values. -/
def frameLocals (params : List Nat) (vs : List Val) : Locals := fun i =>
  match params.idxOf? i with
  | some k => vs[k]?
  | none => none

structure State where
  locals : Locals
  mem : Mem
  /-- Inside a call that appears in an expression: memory writes are UB
      (the translator only emits expression calls to read-only functions,
      and this makes the semantics enforce it). -/
  ro : Bool := false

inductive Outcome where
  | normal | brk | cont | ret (v : Option Val)
  deriving Repr

def isPtr (v : Val) : Bool :=
  match v with
  | .ptr _ _ => true
  | .null => true
  | _ => false

/-- The caller's error stack is an object of its own: block `errBlockId`,
    offset 0. The parser only passes its address on. -/
def errBlockId : Nat := 4097

/-- `v` is null or the address of the caller's error stack. -/
def errArg : Val → Bool
  | .null => true
  | .ptr b o => b == errBlockId && o == 0
  | _ => false

/-- Severity or error code: a `uint32_t` in range. -/
def u32Arg : Val → Bool
  | .int t n => t == IntTy.u32 && decide (n < 4294967296)
  | _ => false

/-- What a push may be called with. The first argument is the caller's error
    stack or null; severity and code are `uint32_t`. The two C functions are
    told apart by the second argument:
    `tg3__error_push(es, severity, code, message, json_path, byte_offset)` and
    `tg3__error_pushf(es, arena, severity, code, json_path, format, ...)`. -/
def sinkOk : List Val → Bool
  | es :: .int t s :: c :: _ :: _ :: [.int t' _] => errArg es && u32Arg (.int t s) && u32Arg c && t' == IntTy.i64
  | es :: a :: s :: c :: _ :: _ :: _ => errArg es && isPtr a && u32Arg s && u32Arg c
  | _ => false

def truthy : Val → Res Bool
  | .int _ n => .ok (n != 0)
  | .ptr _ _ => .ok true
  | .null => .ok false
  | .f64 _ => .ub

def boolVal (b : Bool) : Val := .int IntTy.i32 (if b then 1 else 0)

/-- Operand of type `t`. Type mismatches (a translator bug) are UB. Every
    value produced by the semantics is normalized (`n < 2^width`): constants
    are normalized by the translator, loads decode `width/8` bytes, and every
    operation reduces modulo `2^width`. -/
def intOf (t : IntTy) : Val → Res Nat
  | .int t' n => if t = t' then .ok n else .ub
  | _ => .ub

/-- Arithmetic result: signed overflow is UB, unsigned wraps. -/
def arith (t : IntTy) (z : Int) : Res Val :=
  if t.signed then (if t.inRange z then .ok (.int t (t.wrap z)) else .ub)
  else .ok (.int t (t.wrap z))

/-- IEEE comparison key on bit patterns (see `GlTF.F64.key`). -/
def f64Key (bits : Nat) : Int :=
  let m : Int := (bits % 2^63 : Nat)
  if bits / 2^63 % 2 = 1 then -m else m
def f64IsNaN (bits : Nat) : Bool := (bits / 2^52) % 2^11 = 2047 && bits % 2^52 != 0

def binF64 (op : BinOp) (a b : Nat) : Res Val :=
  let nan := f64IsNaN a || f64IsNaN b
  let ka := f64Key a
  let kb := f64Key b
  match op with
  | .lt => .ok (boolVal (!nan && decide (ka < kb)))
  | .le => .ok (boolVal (!nan && decide (ka ≤ kb)))
  | .gt => .ok (boolVal (!nan && decide (ka > kb)))
  | .ge => .ok (boolVal (!nan && decide (ka ≥ kb)))
  | .eq => .ok (boolVal (!nan && decide (ka = kb)))
  | .ne => .ok (boolVal (nan || decide (ka ≠ kb)))
  | _ => .ub

def binInt (op : BinOp) (t : IntTy) (va vb : Val) : Res Val :=
  match op with
  | .shl | .shr => do
    -- operands are promoted independently; the result has the left type
    let a ← intOf t va
    let (tb, b) ← match vb with
      | .int tb b => pure (tb, b)
      | _ => .ub
    let k := tb.toInt b
    guard (decide (0 ≤ k) && decide (k < t.width))
    let k := k.toNat
    if op = .shl then
      if t.signed then
        if t.toInt a < 0 then .ub else arith t (t.toInt a * 2 ^ k)
      else pure (.int t ((a * 2 ^ k) % t.modulus))
    else pure (.int t (if t.signed then t.wrap (t.toInt a / 2 ^ k) else a / 2 ^ k))
  | _ => do
    let a ← intOf t va
    let b ← intOf t vb
    if t.signed then
      let za := t.toInt a
      let zb := t.toInt b
      match op with
      | .add => arith t (za + zb)
      | .sub => arith t (za - zb)
      | .mul => arith t (za * zb)
      | .div => if zb = 0 then .ub else arith t (za.tdiv zb)
      | .mod => if zb = 0 then .ub else
          if t.inRange (za.tdiv zb) then pure (.int t (t.wrap (za.tmod zb))) else .ub
      | .band => pure (.int t (a &&& b))
      | .bor => pure (.int t (a ||| b))
      | .bxor => pure (.int t (a ^^^ b))
      | .lt => pure (boolVal (decide (za < zb)))
      | .le => pure (boolVal (decide (za ≤ zb)))
      | .gt => pure (boolVal (decide (za > zb)))
      | .ge => pure (boolVal (decide (za ≥ zb)))
      | .eq => pure (boolVal (decide (za = zb)))
      | .ne => pure (boolVal (decide (za ≠ zb)))
      | _ => .ub
    else
      -- unsigned arithmetic is arithmetic modulo 2^width, computed on `Nat`
      let M := t.modulus
      match op with
      | .add => pure (.int t ((a + b) % M))
      | .sub => pure (.int t (if b ≤ a then a - b else a + M - b))
      | .mul => pure (.int t ((a * b) % M))
      | .div => if b = 0 then .ub else pure (.int t (a / b))
      | .mod => if b = 0 then .ub else pure (.int t (a % b))
      | .band => pure (.int t (a &&& b))
      | .bor => pure (.int t (a ||| b))
      | .bxor => pure (.int t (a ^^^ b))
      | .lt => pure (boolVal (decide (a < b)))
      | .le => pure (boolVal (decide (a ≤ b)))
      | .gt => pure (boolVal (decide (a > b)))
      | .ge => pure (boolVal (decide (a ≥ b)))
      | .eq => pure (boolVal (decide (a = b)))
      | .ne => pure (boolVal (decide (a ≠ b)))
      | _ => .ub

/-- Pointer comparison: `==`/`!=` only (C relational comparison of unrelated
    pointers is unspecified). -/
def ptrEq (a b : Val) : Bool :=
  match a, b with
  | .null, .null => true
  | .ptr x y, .ptr u v => x = u ∧ y = v
  | _, _ => false

def evalBinInt (op : BinOp) (t : Option IntTy) (va vb : Val) : Res Val :=
  match t, va, vb with
  | none, .f64 a, .f64 b => binF64 op a b
  | some t, _, _ => binInt op t va vb
  | _, _, _ => .ub

def evalUn (op : UnOp) (t : IntTy) (v : Val) : Res Val :=
  match op with
  | .lnot => do let b ← truthy v; pure (boolVal (!b))
  | .neg => do let a ← intOf t v; arith t (-(t.toInt a))
  | .bnot => do let a ← intOf t v; pure (.int t (t.modulus - 1 - a))

/-- Binary64 bits of the double nearest to `n`, ties to even. Used for 64-bit
    integers only, so the exponent never overflows. -/
def f64OfNat (n : Nat) : Nat :=
  if n = 0 then 0
  else
    let k := n.log2
    if k ≤ 52 then (1023 + k) * 2 ^ 52 + (n * 2 ^ (52 - k) - 2 ^ 52)
    else
      let d := 2 ^ (k - 52)
      let q := n / d
      let r := n % d
      -- a carry out of the 53-bit significand moves into the exponent field
      let q' := if 2 * r > d ∨ (2 * r = d ∧ q % 2 = 1) then q + 1 else q
      (1023 + k) * 2 ^ 52 + (q' - 2 ^ 52)

def f64OfInt (z : Int) : Nat :=
  if z < 0 then 2 ^ 63 + f64OfNat z.natAbs else f64OfNat z.natAbs

/-- Truncation toward zero; `none` for infinities and NaN. -/
def f64Trunc (bits : Nat) : Option Int :=
  let e := bits / 2 ^ 52 % 2048
  let m := bits % 2 ^ 52
  if e = 2047 then none
  else
    let a : Nat := if e < 1023 then 0
      else if e < 1075 then (2 ^ 52 + m) / 2 ^ (1075 - e)
      else (2 ^ 52 + m) * 2 ^ (e - 1075)
    some (if bits / 2 ^ 63 % 2 = 1 then -(a : Int) else a)

def castToF64 : Val → Res Val
  | .int t n => .ok (.f64 (f64OfInt (t.toInt n)))
  | _ => .ub

def castF64ToInt (t : IntTy) : Val → Res Val
  | .f64 b =>
    match f64Trunc b with
    | some z => if t.inRange z then .ok (.int t (t.wrap z)) else .ub
    | none => .ub
  | _ => .ub

def evalCast (t : IntTy) : Val → Res Val
  | .int t' n =>
    if t'.signed then .ok (.int t (t.wrap (t'.toInt n)))
    else .ok (.int t (n % t.modulus))
  | _ => .ub

/-- Pointer arithmetic may produce any address in `[0, length]` of the
    object (one-past-the-end included); anything else is UB. -/
def ptrAdd (m : Mem) (p : Val) (delta : Int) : Res Val :=
  match p with
  | .ptr b o =>
    match m b with
    | none => .ub
    | some blk =>
      let o' := (o : Int) + delta
      if 0 ≤ o' ∧ o' ≤ blk.length then .ok (.ptr b o'.toNat) else .ub
  | _ => .ub

/-- Relational comparison of two non-null pointers into the same block. -/
def ptrRel (op : BinOp) (va vb : Val) : Res Val :=
  match va, vb with
  | .ptr ba oa, .ptr bb ob =>
      if ba = bb then
        match op with
        | .lt => .ok (boolVal (decide (oa < ob)))
        | .le => .ok (boolVal (decide (oa ≤ ob)))
        | .gt => .ok (boolVal (decide (oa > ob)))
        | .ge => .ok (boolVal (decide (oa ≥ ob)))
        | _ => .ub
      else .ub
  | _, _ => .ub

/-- Pointer difference `a - b` of two pointers into the same object, as a
    `ptrdiff_t` (`long`). Offsets are bytes, so this is only the C value for
    byte-sized pointees; the translator emits it only for those. -/
def ptrDiff (va vb : Val) : Res Val :=
  match va, vb with
  | .ptr ba oa, .ptr bb ob =>
      if ba = bb then .ok (.int IntTy.i64 (IntTy.i64.wrap ((oa : Int) - ob))) else .ub
  | _, _ => .ub

/-- Non-negative pointer offset (unsigned index, member offset). -/
def evalBin (op : BinOp) (t : Option IntTy) (va vb : Val) : Res Val :=
  if isPtr va && isPtr vb then
    match op with
    | .eq => .ok (boolVal (ptrEq va vb))
    | .ne => .ok (boolVal (!ptrEq va vb))
    | .lt | .le | .gt | .ge => ptrRel op va vb
    | .sub => ptrDiff va vb
    | _ => .ub
  else evalBinInt op t va vb

def ptrAddN (m : Mem) (p : Val) (k : Nat) : Res Val :=
  match p with
  | .ptr b o =>
    match m b with
    | none => .ub
    | some blk => if o + k ≤ blk.length then .ok (.ptr b (o + k)) else .ub
  | _ => .ub

/-- `strlen`: offset of the first zero byte at or after `o`, if any. -/
def strlenFrom (blk : Block) (o : Nat) : Option Nat :=
  if h : o < blk.length then
    if blk[o] = 0 then some o else strlenFrom blk (o + 1)
  else none
termination_by blk.length - o
decreasing_by omega

/-- Number of leading bytes on which `a` and `b` (from offsets `oa`, `ob`)
    agree, capped at `n`. -/
def commonPrefix (a : Block) (oa : Nat) (b : Block) (ob : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    match a[oa]?, b[ob]? with
    | some x, some y => if x = y then 1 + commonPrefix a (oa + 1) b (ob + 1) n else 0
    | _, _ => 0

def memcmpAt (m : Mem) (pa pb : Val) (n : Nat) : Res Val :=
  match pa, pb with
  | .ptr ba oa, .ptr bb ob =>
    match m ba, m bb with
    | some a, some b =>
      if oa + n ≤ a.length ∧ ob + n ≤ b.length then
        let k := commonPrefix a oa b ob n
        if h : k < n then
          match a[oa + k]?, b[ob + k]? with
          | some x, some y => .ok (.int IntTy.i32 (IntTy.wrap IntTy.i32 ((x.toNat : Int) - (y.toNat : Int))))
          | _, _ => .ub
        else .ok (.int IntTy.i32 0)
      else .ub
    | _, _ => .ub
  | _, _ => .ub

def strlenAt (m : Mem) (p : Val) : Res Val :=
  match p with
  | .ptr b o =>
    match m b with
    | none => .ub
    | some blk =>
      match strlenFrom blk o with
      | some e => .ok (.int IntTy.u64 (e - o))
      | none => .ub
  | _ => .ub

/-- Reserved block storing allocator metadata: next block id and remaining
    byte budget, each as an 8-byte little-endian value. -/
def allocMetaBlockId : Nat := 4294967295

/-- Block id base for stack-local scratch blocks. These are heap-sized
    block ids (`< 2^32`, so `ptrPack` never truncates them), in a high range
    reserved from the heap allocator so stack and heap blocks never overlap. -/
def stackBlockBase : Nat := 4000000000

def readAllocMeta (m : Mem) : Option (Nat × Nat) :=
  match m allocMetaBlockId with
  | some blk =>
      if 16 ≤ blk.length then
        some (decodeLE (blk.take 8), decodeLE ((blk.drop 8).take 8))
      else none
  | none => none

def writeAllocMeta (m : Mem) (next rem : Nat) : Mem :=
  m.upd allocMetaBlockId (encodeLE 8 next ++ encodeLE 8 rem)

/-- Deterministic constrained allocation step.  Failure (or an absent/invalid
    metadata block) returns `(none, m)` unchanged. -/
def allocStep (m : Mem) (size : Nat) : Res (Option Nat × Mem) :=
  match readAllocMeta m with
  | none => .ok (none, m)
  | some (next, rem) =>
      if size > rem ∨ 4294967296 ≤ next ∨ next = allocMetaBlockId ∨
          stackBlockBase ≤ next ∨ (m next).isSome then
        .ok (none, m)
      else
        let m1 := (writeAllocMeta m (next + 1) (rem - size)).upd next
          (List.replicate size 0)
        .ok (some next, m1)

/-! ### Callbacks

Block `extBlockId` stands for the world of the callbacks. It holds the ids of
the files that `read_file` handed out and `free_file` has not taken back, the
last one first, and then a script: arbitrary bytes that decide what the
callbacks will do. The program never looks at the block, and the theorems hold
for every script, so for every behaviour the contract allows.

A script is a sequence of answers, one for each call of `read_file` or of a
stream callback. The first byte of an answer is its kind:

* 0: failure; 16 bytes that a failed `read_file` leaves in its outputs.
* 1: success without data; 8 bytes with the size that `read_file` reports.
* 2: a file, but only for one path; `read_file` fails for all others.
* else: a file, whatever the path.

The last two hold the length of a path (4 bytes), the path, the length of the
file (4 bytes) and its contents. A stream callback returns the 4 bytes after the
kind. How long an answer is does not depend on the question, so the answer to
the k-th call is at a fixed place (`scriptAt`). A script that has run out reads
as zeros. -/

def extBlockId : Nat := 4099

def extHead (blk : Block) : Nat := 4 + 8 * decodeLE (blk.take 4)

def extMk (opens : List Nat) (script : List UInt8) : Block :=
  encodeLE 4 opens.length ++ opens.flatMap (encodeLE 8) ++ script

/-- The first `n` bytes of a script. -/
def scriptTake (s : List UInt8) (n : Nat) : List UInt8 := s.take n ++ List.replicate (n - s.length) 0

def scriptNum (s : List UInt8) (o : Nat) : Nat := decodeLE (scriptTake (s.drop o) 4)

/-- The path in an answer that is a file, what follows it, and the contents. -/
def scriptKey (s : List UInt8) : List UInt8 := (s.drop 5).take (scriptNum s 1)
def scriptBody (s : List UInt8) : List UInt8 := (s.drop 5).drop (scriptKey s).length
def scriptData (s : List UInt8) : List UInt8 := ((scriptBody s).drop 4).take (scriptNum (scriptBody s) 0)

/-- The script after the first answer. -/
def scriptNext (s : List UInt8) : List UInt8 :=
  match (scriptTake s 1).headD 0 with
  | 0 => s.drop 17
  | 1 => s.drop 9
  | _ => ((scriptBody s).drop 4).drop (scriptData s).length

/-- The script after `k` calls. -/
def scriptAt (s : List UInt8) : Nat → List UInt8
  | 0 => s
  | k + 1 => scriptNext (scriptAt s k)

/-- The file that the first answer of the script gives for `path`. Success
    without data is a file without bytes if the size is 0. -/
def fileOf (s path : List UInt8) : Option (List UInt8) :=
  match (scriptTake s 1).headD 0 with
  | 0 => none
  | 1 => if decodeLE (scriptTake (s.drop 1) 8) = 0 then some [] else none
  | 2 => if scriptKey s = path then some (scriptData s) else none
  | _ => some (scriptData s)

/-- What `read_file` does for `path`: the return value, the bytes it leaves in
    `*out_data` and `*out_size`, the memory with the new file, and the file's id.

    * It returns 0, and the outputs hold garbage.
    * It returns nonzero without data: `*out_data` is null, `*out_size` is
      anything.
    * It returns nonzero with a file: a fresh block of `*out_size` bytes (less
      than 4 GiB) with arbitrary contents. This needs memory, and a free entry
      in the list of open files (`full`), which has 2^32 - 1. -/
def extAnswer (m : Mem) (full : Bool) (path s : List UInt8) : Res (Nat × List UInt8 × List UInt8 × Mem × Option Nat) :=
  let tag := (scriptTake s 1).headD 0
  if tag = 1 then .ok (1, encodeLE 8 0, scriptTake (s.drop 1) 8, m, none)
  else match fileOf s path with
    | none => .ok (0, scriptTake (s.drop 1) 8, scriptTake (s.drop 9) 8, m, none)
    | some data =>
      match (if full then .ok (none, m) else allocStep m data.length) with
      | .ok (some id, m') => .ok (tag.toNat, encodeLE 8 (ptrPack (.ptr id 0)), encodeLE 8 data.length, m'.upd id data, some id)
      | _ => .ok (0, encodeLE 8 0, encodeLE 8 0, m, none)

/-- First unused block id in `[start, start + fuel)`, if any. -/
def findFreeBlock (m : Mem) (start : Nat) (fuel : Nat) : Option Nat :=
  match fuel with
  | 0 => none
  | fuel + 1 => if (m start).isSome then findFreeBlock m (start + 1) fuel else some start

/-- Memory after a call with stack cleanup: blocks at or above
    `stackBlockBase` that were absent in the caller's memory are released;
    caller-owned blocks (including caller stack blocks) keep their updated
    contents. -/
def restoreStack (m0 m : Mem) : Mem :=
  fun x => if x < stackBlockBase then m x else
    match m0 x with
    | none => none
    | some _ => m x

/-- Repeated reads of a caller-owned cell would visit both branches of
    every previous restore. Capture the first few updated slots once.
    Deeper stacks and ordinary blocks use the original semantics. -/
@[noinline] private def cachedCells (m : Mem) (slots : List (Option Block)) : Mem :=
  fun x => if x < stackBlockBase then m x else
    match slots[x-stackBlockBase]? with
    | some v => v
    | none => m x

private def restoreCached (m₀ m : Mem) : Mem :=
  let out := restoreStack m₀ m
  cachedCells out ((List.range 16).map fun i => out (stackBlockBase + i))

theorem restoreCached_eq : @restoreStack = @restoreCached := by
  funext m₀ m x
  unfold restoreCached cachedCells
  split
  · rfl
  · rename_i h
    rw [List.getElem?_map]
    cases g : (List.range 16)[x-stackBlockBase]? with
    | none => rfl
    | some i =>
      have e := List.getElem_of_getElem? g
      have eq : x-stackBlockBase = i := by simp at e; exact e.2
      simp only [Option.map_some,← eq,Nat.add_sub_of_le (Nat.le_of_not_lt h)]

def restoredState (s : State) (m : Mem) : State :=
  { s with mem := restoreStack s.mem m }

private def restoredStateCached (s : State) (m : Mem) : State :=
  let out := restoreStack s.mem m
  { s with mem := cachedCells out ((List.range 16).map fun i => out (stackBlockBase + i)) }

@[csimp] theorem restoredState_eq : restoredState = restoredStateCached := by
  funext s m
  unfold restoredState
  rw [restoreCached_eq]
  rfl

/-- Reserved block id of the `dtoa` token oracle (distinct from literals
    4096, error stack 4097, format buffer 4098, callbacks 4099). -/
def dtoaBlockId : Nat := 4100

/-- Find the token bytes for `bits` in an oracle block made of records
    `encodeLE 8 bits ++ [len] ++ token` (`len < 64`, `9 + len ≤ length`). -/
def dtoaFind (blk : Block) (bits : Nat) : Option Block :=
  if h : blk.length < 9 then none
  else
    let b0 := decodeLE (blk.take 8)
    let n := (blk[8]'(by omega)).toNat
    if h : n < 64 ∧ 9 + n ≤ blk.length then
      if b0 = bits then some ((blk.drop 9).take n)
      else dtoaFind (blk.drop (9 + n)) bits
    else none
termination_by blk.length
decreasing_by
  simp only [List.length_drop]
  omega

/-- The contract of the callbacks. The function pointer comes first in the
    arguments and must not be null; `user_data` is left out.

    `read_file(out_data, out_size, path, path_len)`: `path` holds `path_len`
    readable bytes and a NUL after them, and both outputs are writable.

    `free_file(data, size)`: `data` and `size` are what the last `read_file`
    whose file is still open returned. Afterwards the block is gone.

    `on_...(item)`: all bytes of the element are readable. The result is any
    32-bit number. -/
def extStep (k : ExtCall) (m : Mem) (vs : List Val) : Res (Val × Mem) :=
  match k, vs with
  | .stack size, [] =>
      if size < 4294967296 then
        match findFreeBlock m stackBlockBase 65536 with
        | none => .ub
        | some b => .ok (.ptr b 0, m.upd b (List.replicate size 0))
      else .ub
  | .dtoa, [.f64 bits, .ptr nb no] =>
      if bits < 18446744073709551616 then
        match m dtoaBlockId with
        | none => .ub
        | some oblk =>
          match dtoaFind oblk bits with
          | none => .ub
          | some t => do
            let m' ← writeBytes m nb no t
            pure (.ptr nb (no + t.length), m')
      else .ub
  | _, _ =>
    match m extBlockId with
    | none => .ub
    | some blk =>
      let h := extHead blk
      match k, vs with
    | .readFile, [.ptr _ _, .ptr pb po, .ptr nb no, .ptr b o, .int _ len] => do
      let path ← readBytes m b o (len + 1)
      guard (path[len]? == some 0)
      let s := scriptNext (blk.drop h)
      let (r, pv, nv, m1, id) ← extAnswer m (decide (4294967295 ≤ decodeLE (blk.take 4))) (path.take len) (blk.drop h)
      let m2 ← writeBytes m1 pb po pv
      let m3 ← writeBytes m2 nb no nv
      let blk' := match id with
        | none => blk.take h ++ s
        | some id => encodeLE 4 (decodeLE (blk.take 4) + 1) ++ encodeLE 8 id ++ (blk.take h).drop 4 ++ s
      pure (.int IntTy.i32 r, m3.upd extBlockId blk')
    | .freeFile, [.ptr _ _, .ptr b 0, .int _ n] => do
      guard (b != allocMetaBlockId && b != extBlockId && 12 ≤ h && h ≤ blk.length && decodeLE ((blk.drop 4).take 8) == b)
      match m b with
      | none => .ub
      | some f => do
        guard (f.length == n)
        pure (.null, (m.erase b).upd extBlockId (encodeLE 4 (decodeLE (blk.take 4) - 1) ++ blk.drop 12))
    | .stream size, [.ptr _ _, .ptr b o] => do
      let _ ← readBytes m b o size
      let s := blk.drop h
      pure (.int IntTy.u32 (scriptNum s 1), m.upd extBlockId (blk.take h ++ scriptNext s))
    | _, _ => .ub

mutual
def evalExpr (p : Prog) : Nat → State → Expr → Res Val
  | 0, _, _ => .timeout
  | fuel + 1, s, e =>
    match e with
    | .const v => .ok v
    | .var i => match s.locals i with
      | some v => .ok v
      | none => .ub
    | .load ty a => do
      let pa ← evalExpr p fuel s a
      load s.mem ty pa
    | .index base idx elem => do
      let pb ← evalExpr p fuel s base
      let vi ← evalExpr p fuel s idx
      match vi with
      | .int t n => if t.signed then ptrAdd s.mem pb (t.toInt n * elem) else ptrAddN s.mem pb (n * elem)
      | _ => .ub
    | .field base off => do
      let pb ← evalExpr p fuel s base
      ptrAddN s.mem pb off
    | .bin op t a b => do
      let va ← evalExpr p fuel s a
      let vb ← evalExpr p fuel s b
      evalBin op t va vb
    | .un op t a => do
      let va ← evalExpr p fuel s a
      evalUn op t va
    | .cast t a => do
      let va ← evalExpr p fuel s a
      evalCast t va
    | .land a b => do
      let va ← evalExpr p fuel s a
      let ba ← truthy va
      if ba then do
        let vb ← evalExpr p fuel s b
        let bb ← truthy vb
        pure (boolVal bb)
      else pure (boolVal false)
    | .lor a b => do
      let va ← evalExpr p fuel s a
      let ba ← truthy va
      if ba then pure (boolVal true)
      else do
        let vb ← evalExpr p fuel s b
        let bb ← truthy vb
        pure (boolVal bb)
    | .cond c a b => do
      let vc ← evalExpr p fuel s c
      let bc ← truthy vc
      if bc then evalExpr p fuel s a else evalExpr p fuel s b
    | .memcmp pa pb pn => do
      let va ← evalExpr p fuel s pa
      let vb ← evalExpr p fuel s pb
      let vn ← evalExpr p fuel s pn
      match vn with
      | .int t n => memcmpAt s.mem va vb n
      | _ => .ub
    | .strlen pa => do
      let va ← evalExpr p fuel s pa
      strlenAt s.mem va
    | .f64FromBits a => do
      let va ← evalExpr p fuel s a
      match va with
      | .int t n => if t = IntTy.u64 then .ok (.f64 (n % 2 ^ 64)) else .ub
      | _ => .ub
    | .f64ToBits a => do
      let va ← evalExpr p fuel s a
      match va with
      | .f64 n => .ok (.int .u64 n)
      | _ => .ub
    | .f64OfInt a => do
      let va ← evalExpr p fuel s a
      castToF64 va
    | .f64ToInt t a => do
      let va ← evalExpr p fuel s a
      castF64ToInt t va
    | .call f args => do
      let vs ← evalArgs p fuel s args
      match p f with
      | none => .ub
      | some fn =>
        if fn.params.length = vs.length then do
          let (o, _) ← execStmt p fuel ⟨frameLocals fn.params vs, s.mem, true⟩ fn.body
          match o with
          | .ret (some v) => .ok v
          | _ => .ub
        else .ub

def evalArgs (p : Prog) : Nat → State → List Expr → Res (List Val)
  | 0, _, _ => .timeout
  | _ + 1, _, [] => .ok []
  | fuel + 1, s, e :: es => do
    let v ← evalExpr p fuel s e
    let vs ← evalArgs p fuel s es
    pure (v :: vs)

def execStmt (p : Prog) : Nat → State → Stmt → Res (Outcome × State)
  | 0, _, _ => .timeout
  | fuel + 1, s, st =>
    match st with
    | .skip => .ok (.normal, s)
    | .set i e => do
      let v ← evalExpr p fuel s e
      pure (.normal, { s with locals := s.locals.upd i v })
    | .store ty a e => do
      let pa ← evalExpr p fuel s a
      let v ← evalExpr p fuel s e
      guard (!s.ro)
      let m ← store s.mem ty pa v
      pure (.normal, { s with mem := m })
    | .eval e => do
      let _ ← evalExpr p fuel s e
      pure (.normal, s)
    | .call dst f args => do
      let vs ← evalArgs p fuel s args
      match p f with
      | none => .ub
      | some fn =>
        if fn.params.length = vs.length then do
          let (o, s') ← execStmt p fuel ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn.body
          let s2 : State := { s with mem := s'.mem }
          match o, dst with
          | .ret (some v), some d => pure (.normal, { s2 with locals := s2.locals.upd d v })
          | .ret _, none => pure (.normal, s2)
          | .normal, none => pure (.normal, s2)
          | _, _ => .ub
        else .ub
    | .callS dst f args => do
      let vs ← evalArgs p fuel s args
      match p f with
      | none => .ub
      | some fn =>
        if fn.params.length = vs.length then do
          let (o, s') ← execStmt p fuel ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn.body
          let s2 : State := restoredState s s'.mem
          match o, dst with
          | .ret (some v), some d => pure (.normal, { s2 with locals := s2.locals.upd d v })
          | .ret _, none => pure (.normal, s2)
          | .normal, none => pure (.normal, s2)
          | _, _ => .ub
        else .ub
    | .alloc dst e => do
      let v ← evalExpr p fuel s e
      match v with
      | .int _ n => do
        let (oid, m') ← allocStep s.mem n
        let pv : Val := match oid with
          | some id => .ptr id 0
          | none => .null
        let s2 : State := { s with mem := m' }
        match dst with
        | some d => pure (.normal, { s2 with locals := s2.locals.upd d pv })
        | none => pure (.normal, s2)
      | _ => .ub
    | .sink args => do
      let vs ← evalArgs p fuel s args
      guard (!s.ro)
      guard (sinkOk vs)
      pure (.normal, s)
    | .ext k dst args => do
      let vs ← evalArgs p fuel s args
      guard (!s.ro)
      let (v, m') ← extStep k s.mem vs
      let s2 : State := { s with mem := m' }
      match dst with
      | some d => pure (.normal, { s2 with locals := s2.locals.upd d v })
      | none => pure (.normal, s2)
    | .memcpy de se ne => do
      let dv ← evalExpr p fuel s de
      let sv ← evalExpr p fuel s se
      let nv ← evalExpr p fuel s ne
      guard (!s.ro)
      match nv with
      | .int _ n => do
        let m' ← memcpyMem s.mem dv sv n
        pure (.normal, { s with mem := m' })
      | _ => .ub
    | .free pe se => do
      let pv ← evalExpr p fuel s pe
      let sv ← evalExpr p fuel s se
      guard (!s.ro)
      match pv, sv with
      | .ptr b 0, .int _ n =>
        if b = allocMetaBlockId then .ub
        else match s.mem b with
          | some blk => if blk.length = n then pure (.normal, { s with mem := s.mem.erase b })
                        else .ub
          | none => .ub
      | _, _ => .ub
    | .freeAny pe => do
      let pv ← evalExpr p fuel s pe
      guard (!s.ro)
      match pv with
      | .null => pure (.normal, s)
      | .ptr b 0 =>
        if b = allocMetaBlockId then .ub
        else match s.mem b with
          | some _ => pure (.normal, { s with mem := s.mem.erase b })
          | none => .ub
      | _ => .ub
    | .seq a b => do
      let (o, s1) ← execStmt p fuel s a
      match o with
      | .normal => execStmt p fuel s1 b
      | o => pure (o, s1)
    | .ite c a b => do
      let vc ← evalExpr p fuel s c
      let bc ← truthy vc
      if bc then execStmt p fuel s a else execStmt p fuel s b
    | .loop body step => do
      let (o, s1) ← execStmt p fuel s body
      match o with
      | .brk => pure (.normal, s1)
      | .ret v => pure (.ret v, s1)
      | .normal | .cont => do
        let (o2, s2) ← execStmt p fuel s1 step
        match o2 with
        | .normal => execStmt p fuel s2 (.loop body step)
        | _ => .ub  -- the step of a `for` is an expression statement
    | .brk => .ok (.brk, s)
    | .cont => .ok (.cont, s)
    | .ret none => .ok (.ret none, s)
    | .ret (some e) => do
      let v ← evalExpr p fuel s e
      pure (.ret (some v), s)
end

/-- Call function `f` with argument values `args` in memory `m`. -/
def callFunc (p : Prog) (fuel : Nat) (f : Nat) (args : List Val) (m : Mem) :
    Res (Option Val × Mem) :=
  match p f with
  | none => .ub
  | some fn =>
    if fn.params.length = args.length then
      match execStmt p fuel ⟨frameLocals fn.params args, m, false⟩ fn.body with
      | .ok (.ret v, s') => .ok (v, s'.mem)
      | .ok (.normal, s') => .ok (none, s'.mem)
      | .ok _ => .ub
      | .ub => .ub
      | .timeout => .timeout
    else .ub

end GlTF.C
