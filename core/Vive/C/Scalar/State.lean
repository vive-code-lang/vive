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

/-- First matching declaration in a frame. A field or nested dereference
    cannot name a whole declared variable. -/
@[inline] def Place.index? (p : Place) (vars : List α) (name : α → String) (pointer : α → Bool) :=
  match p with
  | .name id => vars.findIdx? fun v => !pointer v && name v == id
  | .deref (.name id) => vars.findIdx? fun v => pointer v && name v == id
  | _ => none

theorem Place.index?_eq (p : Place) (vars : List α) (name : α → String) (pointer : α → Bool) :
    p.index? vars name pointer = (vars.map fun v => Place.declared (name v) (pointer v)).idxOf? p := by
  simp only [List.idxOf?,List.findIdx?_map,Function.comp_def]
  unfold Place.index?
  split
  case h_3 =>
    rename_i hn hd
    symm
    apply List.findIdx?_eq_none_iff.mpr
    intro v _
    cases pointer v <;> simp [Place.declared]
    · exact fun eq => hn _ eq.symm
    · exact fun eq => hd _ eq.symm
  all_goals
    congr 1
    funext v
    apply Bool.eq_iff_iff.mpr
    cases pointer v <;> simp [Place.declared]

/-- Each live automatic object in a call gets a distinct cell. -/
def Worker.address (w : Worker B) : Address := (w.vars.map Variable.place).idxOf

/-- Search the two declaration lists in order without allocating a combined frame. -/
private def Worker.locate (w : Worker B) (p : Place) :=
  match p.index? w.params Variable.name Variable.pointer with
  | some i => i
  | none => w.params.length + (p.index? w.locals Variable.name Variable.pointer).getD w.locals.length

@[csimp] private theorem Worker.address_eq : @Worker.address = @Worker.locate := by
  funext b w p
  simp only [Worker.address,Worker.vars,Worker.locate,Place.index?_eq,List.map_append,
    List.idxOf,List.findIdx_eq_getD_findIdx?,List.findIdx?_append,List.length_append,List.length_map]
  change _ = match (w.params.map Variable.place).idxOf? p with
    | some i => i
    | none => w.params.length + ((w.locals.map Variable.place).idxOf? p).getD w.locals.length
  unfold List.idxOf?
  cases (w.params.map Variable.place).findIdx? (· == p) <;>
    cases (w.locals.map Variable.place).findIdx? (· == p) <;> simp [Nat.add_comm]

def Worker.storage (w : Worker B) (xs : List Int) : Store :=
  fun i => (w.vars[i]?).map fun v => ⟨v.ty, xs[i]?, true⟩

inductive Status where
  | running (state : Exit)
  | returned (ok : Bool) (store : Store)
  | undefined

end Vive.C.Scalar
