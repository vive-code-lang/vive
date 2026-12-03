-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Values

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
  | .index table _ => some table.ty

def Expr.eval (get : Lookup) : Expr → Option Number
  | .load src => do
    let cell ← get src
    return ⟨cell.ty, ← cell.contents⟩
  | .literal ty n => if 0 ≤ n ∧ n ≤ ty.upper then some ⟨ty,n⟩ else none
  | .cast ty x => do return converted ty (← x.eval get).val
  | .unary op x => do Scalar.unary op (← x.eval get)
  | .binary op x y => do Scalar.binary op (← x.eval get) (← y.eval get)
  | .andAlso x y => do
    if (← x.eval get).val == 0 then return truth false
    return truth ((← y.eval get).val != 0)
  | .orElse x y => do
    if (← x.eval get).val != 0 then return truth true
    return truth ((← y.eval get).val != 0)
  | .cond c yes no => do
    let t := (← yes.type get).common (← no.type get)
    let v ← if (← c.eval get).val != 0 then yes.eval get else no.eval get
    return converted t v.val
  | .index table atIndex => do
    let i := (← atIndex.eval get).val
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
def Action.exec (addr : Address) (k : Continuation) (a : Action) (s : State) : Option Exit := do
  let get := s.lookup addr
  match a with
  | .initializeConst i e =>
    let old ← s.locals i
    let n ← e.eval get
    k { s with locals := put s.locals i ⟨old.ty,some (old.ty.convert n.val),false⟩ }
  | .assign dst e => k (← s.write addr dst (← e.eval get).val)
  | .branch test label =>
    if (← test.eval get).val != 0 then return ⟨label,s.store⟩
    k s
  | .overflow op x y dst label =>
    let exact := op.exact (← x.eval get).val (← y.eval get).val
    let after ← s.write addr dst exact
    if (← after.lookup addr dst).contents != some exact then return ⟨label,after.store⟩
    k after

def execute (addr : Address) (body : List Action) (k : Continuation) : Continuation :=
  body.foldr (fun a rest => a.exec addr rest) k

structure Fragment where
  declarations : List CType
  body : List Action
  next : String
  deriving DecidableEq, Repr

def State.enter (decls : List CType) (store : Store) : State :=
  ⟨store,fun i => decls[i]?.map (fun ty => ⟨ty,none,true⟩)⟩

def Fragment.exec (f : Fragment) (addr : Address) (store : Store) : Option Exit :=
  execute addr f.body (fun s => some ⟨f.next,s.store⟩) (.enter f.declarations store)

end Vive.C.Scalar
