-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Loans
import Vive.Analysis.Reachable

/-! Retirement traverses the current parent edges of expiring local
    windows. At a join, valid paths through those descriptors can
    have opposite orders. Each endpoint of a finite path supplies
    an origin of the surviving descriptor. -/
namespace Vive.Core.WindowOrigins

abbrev Frame := Array SlotState

def parents (f : Frame) (i : Nat) := (f[i]?.getD .vacant).parents

/-- Follow a parent edge only while its holder is retiring. -/
def children (f : Frame) (ends : List Nat) (i : Nat) :=
  if ends.contains i then parents f i else []

def walk (f : Frame) (ends : List Nat) (i : Nat) : Except String (List Nat) :=
  .ok (children f ends i)

def keep (ends : List Nat) (found : List Nat) (i : Nat) := if ends.contains i then found else i :: found

/-- Discover each descriptor once and collect surviving slots in the
    canonical order used by joins. -/
def sources (f : Frame) (ends : List Nat) (i : Nat) :=
  match Analysis.Reachable.foldFromRoots (parents f i) id (walk f ends) (keep ends) [] with
  | .ok kept => kept.value.mergeSort
  | .error _ => []

def state : List Nat → SlotState
  | [] => .unresolved
  | first :: rest => .fromOrigins first rest

def active (f : Frame) (ends : List Nat) (i : Nat) :=
  (parents f i).any ends.contains && (f[i]?.getD .vacant).isRead && !ends.contains i

theorem active_iff :
    active f ends i ↔ (f[i]?.getD .vacant).isRead ∧ (parents f i).any ends.contains ∧ i ∉ ends := by
  simp [active, and_assoc, and_left_comm]

def Productive (f : Frame) (ends xs : List Nat) :=
  ∀ i ∈ xs, active f ends i → sources f ends i ≠ []

instance : Decidable (Productive f ends xs) := by unfold Productive; infer_instance

def update (f : Frame) (ends : List Nat) (i : Nat) : Option SlotState :=
  if active f ends i then some (state (sources f ends i)) else none

end Vive.Core.WindowOrigins
