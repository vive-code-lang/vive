-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Execution
import Vive.C.Scalar.Rotation
import Vive.C.Scalar.Expressions

/-! Execution of the specialization that precedes an ordinary scalar
    shift. The immutable local objects have declaration order indices.
    Both result arms write to the same outer destination. -/
namespace Vive.C.Scalar.Rotation
open Core.IR (WordWidth)

def names := ["value","count","incoming","shift","high","low","k","rotated"]
def scope (n : Nat) : Parser.Scope := { names := names.take n, intrinsics := true }
def source := Expr.load (.temp 0)
def amount := Expr.load (.temp 1)
def start := Expr.load (.temp 2)
def steps := Expr.load (.temp 3)
def above := Expr.load (.temp 4)
def low := Expr.load (.temp 5)
def index := Expr.load (.temp 6)
def rotated := Expr.load (.temp 7)

abbrev Locals := List Number

def state (s : Store) (vars : Locals) : State :=
  ⟨s,fun i => vars[i]?.map fun n => ⟨n.ty,some n.val,false⟩⟩

def add (s : Store) (addr : Address) (vars : Locals) (type_ : CType) (term : Expr) : Option Locals := do
  let n ← term.eval ((state s vars).lookup addr)
  return vars ++ [converted type_ n.val]

structure Prelude where
  source : Expr
  amount : Expr
  start : Expr
  steps : Expr
  above : Expr
  test : Expr
  deriving Repr, DecidableEq

def prelude (w : WordWidth) (left native : Bool) (a b : Expr) : Prelude :=
  ⟨a,b,incoming amount,distance w left start,high w source,enabled w native steps above⟩

def Prelude.eval (p : Prelude) (s : Store) (addr : Address) : Option Locals := do
  let vars ← add s addr [] .u64 p.source
  let vars ← add s addr vars .u64 p.amount
  let vars ← add s addr vars .u32 p.start
  let vars ← add s addr vars .u32 p.steps
  add s addr vars .u64 p.above

def Prelude.testAt (p : Prelude) (s : Store) (addr : Address) (vars : Locals) (known : Expr → Bool) : Option Bool := do
  let n ← p.test.eval ((state s vars).lookup addr) { Helpers.specified with known }
  return n.val != 0

inductive Lane where
  | builtin (left : Bool) (source count : Expr)
  | scalar (term : Expr)
  deriving Repr, DecidableEq

def Lane.eval (get : Lookup) (w : WordWidth) : Lane → Option Number
  | .builtin left x k => do return intrinsic w left (← x.eval get) (← k.eval get)
  | .scalar term => (Expr.cast (ty w) term).eval get

structure Finish where
  test : Expr
  input : Expr
  index : Expr
  field : Lane
  short : Expr
  long : Expr
  deriving Repr, DecidableEq

def finish (w : WordWidth) (left native : Bool) : Finish :=
  ⟨fits w steps,.cast (ty w) source,count w start,
    if native then .builtin left low index else .scalar (lane w left low index),
    combine w rotated above steps,tail w source steps⟩

def Finish.inner (f : Finish) (w : WordWidth) (s : Store) (addr : Address) (vars : Locals) : Option Locals := do
  let vars ← add s addr vars (ty w) f.input
  let vars ← add s addr vars .u32 f.index
  let n ← f.field.eval ((state s vars).lookup addr) w
  return vars ++ [n]

def Finish.eval (f : Finish) (w : WordWidth) (s : Store) (addr : Address) (vars : Locals) : Option Number := do
  let get := (state s vars).lookup addr
  if (← f.test.eval get).val == 0 then return ← f.long.eval get
  let local_ ← f.inner w s addr vars
  f.short.eval ((state s local_).lookup addr)

def projections (w : WordWidth) (left : Bool) (first complement second join : Place) : List Action :=
  let read := fun slot => Expr.load (.outer slot)
  [.assign (.outer first) (shifted left source start),
   .assign (.outer complement) (.binary .sub (.literal .u64 w.bits) amount),
   .assign (.outer second) (shifted (!left) source (.binary .band (read complement) (int 63))),
   .assign (.outer join) (.binary .bor (read first) (read second))]

structure Body where
  start : Prelude
  rows : List Action
  finish : Finish
  output : Place
  next : String
  deriving Repr, DecidableEq

def Body.commit (b : Body) (w : WordWidth) (addr : Address) (vars : Locals) (s : State) : Option Exit := do
  let result ← b.finish.eval w s.store addr vars
  let after ← s.write addr (.outer b.output) result.val
  return ⟨b.next,after.store⟩

def Body.eval (b : Body) (w : WordWidth) (addr : Address) (s : Store) (known : Expr → Bool)
    (otherwise : Store → Option Exit) : Option Exit := do
  let vars ← b.start.eval s addr
  if !(← b.start.testAt s addr vars known) then return ← otherwise s
  execute addr b.rows (b.commit w addr vars) (state s vars)

end Vive.C.Scalar.Rotation
