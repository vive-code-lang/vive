-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Tasks
import Vive.Analysis.Reachable

/-!
# Mutable storage reachable by one C worker

An automatic cell, an owner allocation, a typed element region and
a bank row name different physical stores. Track the whole allocation
even for an interior pointer. Static byte literals have immutable
storage. Row addresses additionally reach their logical bank identity.
-/
namespace Vive.C.Service.Body.Scheduling

namespace Inventory
open C.Storage (Base Location Data Access)
open Analysis.Reachable (Reach reachableFromRoots reachableFromRoots_exact)

inductive Place where
  | cell (slot : Nat)
  | owner (id : Nat)
  | region (id : Nat)
  | row (address : Nat)
  | identity (bank : UInt64)
  deriving DecidableEq, Hashable, Repr

def physical : Base → Option Place
  | .automatic slot .. => some (.cell slot)
  | .owned i => some (.owner i)
  | .elements i => some (.region i)
  | .literal _ | .table .. | .null => none

def pointers (xs : Data) := xs.toList.filterMap fun
  | .fragment addr _ => physical addr.base
  | _ => none

def roots : Datum → List Place
  | .parameter _ | .word _ | .bytes _ => []
  | .owner h => (h.ptr.map Place.owner).toList
  | .stored _ bytes => pointers bytes

def links (w : World) : Place → List Place
  | .cell i => (w.cells[i]?.join).elim [] roots
  | .row i => (w.rows[i]?.map (fun r => Place.identity r.bank)).toList
  | .region i => (w.regions[i]?.join).elim [] fun r => r.data.toList.flatMap (pointers ·.2)
  | .owner _ | .identity _ => []

def graph (w : World) (x : Place) : Except String (List Place) := .ok (links w x)

abbrev Owns (w : World) (bases : List Place) (p : Place) := Reach bases (graph w) p

theorem Owns.child (h : Owns w bases p) (edge : x ∈ links w p) : Owns w bases x := .step h rfl edge

theorem Owns.identifier (p : Owns w bases (.row i)) (at_ : w.rows[i]? = some r) :
    Owns w bases (.identity r.bank) := p.child (by simp [links,at_])

def Disjoint (w : World) (left right : List Place) :=
  ∀ p, Owns w left p → ¬Owns w right p

def apart (w : World) (left right : List Place) : Bool := Id.run do
  if left.isEmpty || right.isEmpty then return true
  let .ok one := reachableFromRoots left (graph w) | return false
  let .ok two := reachableFromRoots right (graph w) | return false
  let held := Std.HashSet.ofList one
  return two.all (!held.contains ·)

private theorem absent (p : Owns w [] x) : False := by
  induction p with
  | root h => contradiction
  | step _ _ _ bad => exact bad

theorem checked (ok : apart w left right) : Disjoint w left right := by
  intro p l r
  unfold apart at ok
  dsimp at ok
  split at ok
  · rename_i empty
    have h : left = [] ∨ right = [] := by simpa using empty
    rcases h with one | two
    · rw [one] at l
      exact absent l
    · rw [two] at r
      exact absent r
  split at ok <;> try contradiction
  rename_i one h
  split at ok <;> try contradiction
  rename_i two h'
  have lp := ((reachableFromRoots_exact h).2.1 p).mpr l
  have rp := ((reachableFromRoots_exact h').2.1 p).mpr r
  have bad := List.all_eq_true.mp ok p rp
  simp [Std.HashSet.contains_ofList,lp] at bad

def Assigned (w : World) (xs : List Place) (a : Access) : Prop :=
  match physical a.base with
  | some p => Owns w xs p
  | none => a.write = false

/-- Any two assigned byte ranges can be accessed together. For a
    literal both requests are reads. Otherwise their base differs. -/
theorem Disjoint.access (h : Disjoint w left right) (a : Assigned w left x) (b : Assigned w right y) :
    x.together y := by
  by_cases same_ : x.base = y.base
  · unfold Assigned at a b
    rw [same_] at a
    cases phys : physical y.base <;> simp only [phys] at a b
    · simp [Access.together,a,b]
    · exact (h _ a b).elim
  · simp [Access.together,same_]

theorem Disjoint.banks (h : Disjoint w left right) (l : Owns w left (.row i)) (r : Owns w right (.row j))
    (a : w.rows[i]? = some first) (b : w.rows[j]? = some second) :
    i ≠ j ∧ first.bank ≠ second.bank := by
  refine ⟨fun eq => h _ (eq ▸ l) r,?_⟩
  intro eq
  have left_ := l.identifier a
  rw [eq] at left_
  exact h _ left_ (r.identifier b)

end Inventory

end Vive.C.Service.Body.Scheduling
