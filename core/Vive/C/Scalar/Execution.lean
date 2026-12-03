-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Counters
import Vive.C.Scalar.Packed.Symbol

/-!
# Execution of a C scalar statement fragment

A fragment enters a compound statement, allocates uninitialized local
objects, and exits by jumping to a label in its enclosing function.
Lexically bound local objects have separate storage from the outer frame.
An address map identifies the outer objects selected by lvalues. Use
ordinary, nonvolatile scalar storage and valid typed pointers. Distinct
spelling may denote one address. Reading an uninitialized object,
writing a non-writable object, or evaluating an undefined operation
leaves execution without a result.
-/

namespace Vive.C.Scalar

inductive Place where
  | name (id : String)
  | deref (base : Place)
  | field (base : Place) (id : String)
  deriving DecidableEq, Repr

inductive Object where
  | outer (p : Place)
  | temp (i : Nat)
  deriving DecidableEq, Repr

structure Cell where
  ty : CType
  contents : Option Int
  writable : Bool := true
  deriving DecidableEq, Repr

abbrev Store := Nat → Option Cell
abbrev Address := Place → Nat
abbrev Lookup := Object → Option Cell

def put (s : Store) (i : Nat) (cell : Cell) : Store :=
  fun j => if i = j then some cell else s j

structure State where
  store : Store
  locals : Store

def State.lookup (s : State) (addr : Address) : Lookup
  | .outer p => s.store (addr p)
  | .temp i => s.locals i

def State.write (s : State) (addr : Address) (dst : Object) (v : Int) : Option State := do
  let old ← s.lookup addr dst
  guard old.writable
  let cell := { old with contents := some (old.ty.convert v) }
  match dst with
  | .outer p => return { s with store := put s.store (addr p) cell }
  | .temp i => return { s with locals := put s.locals i cell }

/-- Values after initialization of an immutable C array. -/
structure Table where
  ty : CType
  elements : Array Int
  deriving DecidableEq, Repr

inductive Expr where
  | load (src : Object)
  | literal (ty : CType) (n : Int)
  | cast (ty : CType) (x : Expr)
  | unary (op : Unary) (x : Expr)
  | binary (op : Binary) (x y : Expr)
  | andAlso (x y : Expr)
  | orElse (x y : Expr)
  | cond (c yes no : Expr)
  | compileTime (term : Expr)
  | unpredictable (term : Expr)
  | elementwise (greater : Bool) (left right : Expr)
  | wordSelect (test yes no : Expr)
  | builtinCount (fn : Counter) (value : Expr)
  | wordCount (fn : Counter) (value : Expr)
  | wordExtreme (greater : Bool) (left right : Expr)
  | wordLanes (op : Core.IR.LaneOp) (width : Core.IR.LaneWidth) (left right : Expr)
  | index (table : Table) (atIndex : Expr)
  deriving DecidableEq, Repr

/-- Conditional evaluation requires both result types even though only
    one result expression is evaluated. -/
def Expr.type (get : Lookup) : Expr → Option CType
  | .load src => (get src).map Cell.ty
  | .literal ty _ | .cast ty _ => some ty
  | .unary .logicalNot _ | .andAlso .. | .orElse .. => some .int
  | .unary _ x => (x.type get).map CType.promote
  | .binary op x y => do return op.type (← x.type get) (← y.type get)
  | .cond _ x y => do return (← x.type get).common (← y.type get)
  | .compileTime _ | .builtinCount .. => some .int
  | .unpredictable _ => some .i64
  | .elementwise _ x _ => x.type get
  | .wordSelect .. | .wordExtreme .. | .wordCount .. | .wordLanes .. => some .u64
  | .index table _ => some table.ty

/-- All three helper arguments are evaluated. Conversion to the bool
    parameter discards the magnitude of a nonzero condition. -/
def selectWord (test yes no : Number) : Number :=
  converted .u64 (if test.val ≠ 0 then yes.val else no.val)

def extremeWord (greater : Bool) (left right : Number) : Number :=
  let x := CType.u64.convert left.val
  let y := CType.u64.convert right.val
  ⟨.u64, if greater then max x y else min x y⟩

def elementwise (greater : Bool) (x y : Number) : Option Number :=
  if x.ty = y.ty then some ⟨x.ty,if greater then max x.val y.val else min x.val y.val⟩ else none

/-- Calls made by the scalar fragment. The helper definitions can be
    supplied from a parsed header. The compiler's constant detection
    result is an arbitrary boolean for each operand. -/
structure Helpers where
  select : Number → Number → Number → Option Number
  extreme : Bool → Number → Number → Option Number
  count : Counter → Number → Option Number := fun fn x => some (fn.apply x)
  known : Expr → Bool := fun _ => false

def Helpers.specified : Helpers :=
  { select := fun c x y => some (selectWord c x y), extreme := fun hi x y => some (extremeWord hi x y) }

def Expr.eval (get : Lookup) (e : Expr) (helpers : Helpers := .specified) : Option Number :=
  match e with
  | .load src => do
    let cell ← get src
    return ⟨cell.ty, ← cell.contents⟩
  | .literal ty n => if 0 ≤ n ∧ n ≤ ty.upper then some ⟨ty,n⟩ else none
  | .cast ty x => do return converted ty (← x.eval get helpers).val
  | .unary op x => do Scalar.unary op (← x.eval get helpers)
  | .binary op x y => do Scalar.binary op (← x.eval get helpers) (← y.eval get helpers)
  | .andAlso x y => do
    if (← x.eval get helpers).val == 0 then return truth false
    return truth ((← y.eval get helpers).val != 0)
  | .orElse x y => do
    if (← x.eval get helpers).val != 0 then return truth true
    return truth ((← y.eval get helpers).val != 0)
  | .cond c yes no => do
    let t := (← yes.type get).common (← no.type get)
    let v ← if (← c.eval get helpers).val != 0 then yes.eval get helpers else no.eval get helpers
    return converted t v.val
  | .compileTime term => some (truth (helpers.known term))
  | .unpredictable term => do return converted .i64 (← term.eval get helpers).val
  | .elementwise greater x y => do Scalar.elementwise greater (← x.eval get helpers) (← y.eval get helpers)
  | .builtinCount fn x => do fn.intrinsic (← x.eval get helpers)
  | .wordCount fn x => do helpers.count fn (← x.eval get helpers)
  | .wordSelect c yes no => do helpers.select (← c.eval get helpers) (← yes.eval get helpers) (← no.eval get helpers)
  | .wordExtreme greater x y => do helpers.extreme greater (← x.eval get helpers) (← y.eval get helpers)
  | .wordLanes op w x y => do return Packed.invoke op w (← x.eval get helpers) (← y.eval get helpers)
  | .index table atIndex => do
    let i := (← atIndex.eval get helpers).val
    if i < 0 then none
    return ⟨table.ty,← table.elements[i.toNat]?⟩

inductive Action where
  | initializeConst (localIndex : Nat) (expr : Expr)
  | assign (dst : Object) (expr : Expr)
  | branch (test : Expr) (label : String)
  | overflow (op : Builtin) (x y : Expr) (dst : Object) (label : String)
  deriving DecidableEq, Repr

structure Exit where
  label : String
  store : Store

abbrev Continuation := State → Option Exit

/-- The builtin stores the converted result in its third argument on both
    outcomes. The surrounding conditional branches on its return flag. -/
def Action.exec (addr : Address) (k : Continuation) (a : Action) (s : State) (helpers : Helpers := .specified) : Option Exit := do
  let get := s.lookup addr
  match a with
  | .initializeConst i e =>
    let old ← s.locals i
    let n ← e.eval get helpers
    k { s with locals := put s.locals i ⟨old.ty,some (old.ty.convert n.val),false⟩ }
  | .assign dst e => k (← s.write addr dst (← e.eval get helpers).val)
  | .branch test label =>
    if (← test.eval get helpers).val != 0 then return ⟨label,s.store⟩
    k s
  | .overflow op x y dst label =>
    let exact := op.exact (← x.eval get helpers).val (← y.eval get helpers).val
    let after ← s.write addr dst exact
    if (← after.lookup addr dst).contents != some exact then return ⟨label,after.store⟩
    k after

def executeWith (helpers : Helpers) (addr : Address) (body : List Action) (k : Continuation) : Continuation :=
  body.foldr (fun a rest s => a.exec addr rest s helpers) k

abbrev execute := executeWith .specified

structure Fragment where
  declarations : List CType
  body : List Action
  next : String
  deriving DecidableEq, Repr

def State.enter (decls : List CType) (store : Store) : State :=
  ⟨store,fun i => decls[i]?.map (fun ty => ⟨ty,none,true⟩)⟩

def Fragment.exec (f : Fragment) (addr : Address) (store : Store) (helpers : Helpers := .specified) : Option Exit :=
  executeWith helpers addr f.body (fun s => some ⟨f.next,s.store⟩) (.enter f.declarations store)

theorem Fragment.exec_specified (f : Fragment) (addr : Address) (store : Store) :
    f.exec addr store = execute addr f.body (fun s => some ⟨f.next,s.store⟩) (.enter f.declarations store) := rfl

end Vive.C.Scalar
