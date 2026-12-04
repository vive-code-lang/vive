-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Inventory
import Vive.C.Service.Body.Objects.Separation

/-!
# The contents of a parked worker's reachable storage

For each automatic cell, track its lifetime as well as its payload.
For each bank row, track the complete receipt record. A retained
object reaches exactly the same children after the turn.
-/
namespace Vive.C.Service.Body.Scheduling

namespace Inventory
open Analysis.Reachable (reachableFromRoots reachableFromRoots_exact)

def Same (w z : World) : Place → Prop
  | .cell i => w.life[i]? = z.life[i]? ∧ w.cells[i]? = z.cells[i]?
  | .owner i => w.heap[i]? = z.heap[i]?
  | .region i => w.regions[i]? = z.regions[i]?
  | .row i => w.rows[i]? = z.rows[i]?
  | .identity _ => True

instance (w z : World) (p : Place) : Decidable (Same w z p) := by
  cases p <;> unfold Same <;> infer_instance

theorem Same.edges (h : Same w z p) : links w p = links z p := by
  cases p <;> simp_all [Same,links]

def Retained (w z : World) (xs : List Place) :=
  ∀ p, Owns w xs p → Same w z p

def intact (w z : World) (xs : List Place) : Bool :=
  match reachableFromRoots xs (graph w) with
  | .error _ => false
  | .ok all => all.all fun p => decide (Same w z p)

theorem preserved (ok : intact w z xs) : Retained w z xs := by
  unfold intact at ok
  split at ok <;> try contradiction
  rename_i all result
  intro p path
  exact of_decide_eq_true (List.all_eq_true.mp ok p (((reachableFromRoots_exact result).2.1 p).mpr path))

theorem Retained.reach (h : Retained w z xs) : Owns w xs p ↔ Owns z xs p := by
  constructor
  · intro path
    induction path with
    | root r => exact .root r
    | step from_ edge next ih =>
      cases edge
      rw [(h _ from_).edges] at next
      exact ih.child next
  · intro path
    induction path with
    | root r => exact .root r
    | step from_ edge next ih =>
      cases edge
      rw [←(h _ ih).edges] at next
      exact ih.child next

theorem Retained.bank (h : Retained w z xs) (r : Owns w xs (.row i)) : w.rows[i]? = z.rows[i]? :=
  h _ r

theorem Retained.owner (h : Retained w z xs) (r : Owns w xs (.owner i)) (k : Nat) :
    (w.heap[i]?.join.bind (·.get k)) = (z.heap[i]?.join.bind (·.get k)) := by
  have same : w.heap[i]? = z.heap[i]? := h _ r
  rw [same]

theorem Retained.automatic (h : Retained w z xs) (r : Owns w xs (.cell i)) :
    w.life[i]? = z.life[i]? ∧ w.cells[i]? = z.cells[i]? := h _ r


def Covers (w : World) (xs : List Place) (base : C.Storage.Base) :=
  ∀ p, physical base = some p → Owns w xs p

theorem Retained.location (h : Retained w z xs) (held : Covers w xs base) : Objects.SameAt w z base := by
  cases base <;> first | trivial | exact h _ (held _ rfl)

end Inventory

end Vive.C.Service.Body.Scheduling
