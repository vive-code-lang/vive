-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Values
import Vive.C.Scalar.Syntax

/-! Outer C objects are addressed by the caller. A compound statement
    allocates separate, initially uninitialized local cells. -/
namespace Vive.C.Scalar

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

def State.enter (decls : List CType) (store : Store) : State :=
  ⟨store,fun i => decls[i]?.map (fun ty => ⟨ty,none,true⟩)⟩

structure Exit where
  label : String
  store : Store

abbrev Continuation := State → Option Exit

/-- Each live automatic object in a call gets a distinct cell. -/
def Worker.address (w : Worker B) : Address := (w.vars.map Variable.place).idxOf
def Worker.storage (w : Worker B) (xs : List Int) : Store :=
  fun i => (w.vars[i]?).map fun v => ⟨v.ty, xs[i]?, true⟩

inductive Status where
  | running (state : Exit)
  | returned (ok : Bool) (store : Store)
  | undefined

end Vive.C.Scalar
