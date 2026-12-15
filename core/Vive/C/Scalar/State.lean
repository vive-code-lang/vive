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
  p.whole? fun id ptr => find id ptr vars 0
where
  @[specialize] find (id : String) (ptr : Bool) : List α → Nat → Option Nat
    | [],_ => none
    | v::vs,i => if pointer v == ptr && name v == id then some i else find id ptr vs (i+1)

theorem Place.index?_eq (p : Place) (vars : List α) (name : α → String) (pointer : α → Bool) :
    p.index? vars name pointer = (vars.map fun v => Place.declared (name v) (pointer v)).idxOf? p := by
  unfold Place.index? Place.whole?
  split
  case h_3 =>
    symm
    rw [List.idxOf?_eq_none_iff,List.mem_map]
    rintro ⟨v,_,rfl⟩
    cases e : pointer v <;> simp_all [Place.declared]
  all_goals
    unfold List.idxOf? List.findIdx?
    generalize 0 = i
    induction vars generalizing i with
    | nil => rfl
    | cons v vs ih =>
      by_cases h : pointer v <;> simp [Place.index?.find,List.findIdx?.go,ih,Place.declared,h]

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
