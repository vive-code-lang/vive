-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Loans.Search
import Vive.Core.IR.Slot
import Vive.Core.IR.Operation
import Vive.Analysis.Reachable.Fold

/-! Retirement traverses the current parent edges of expiring local
    descriptors. At a join, valid paths through those descriptors can
    have opposite orders. Each endpoint of a finite path supplies
    an origin of the surviving descriptor. -/
namespace Vive.Core

def Typing.endingSlots : Op → List Nat
  | .endLoans ids => ids
  | .drop i => [i]
  | _ => []

def Typing.scheduled (op : Op) := op matches .endLoans _

namespace WindowOrigins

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

def shared (slots : Array Slot) (i : Nat) : Bool :=
  (slots[i]?.getD default).ty matches .ref _ | .slice _

/-- Scheduled endings can skip shared references and immutable slices.
    All other ancestors must survive as roots. -/
def checkedSources (slots : Array Slot) (scheduled : Bool) (f : Frame) (ends : List Nat) (i : Nat) :=
  let roots := sources f ends i
  if !shared slots i || scheduled && (parents f i).all (CoveredBy.accepts (shared slots) f roots) then roots else []

theorem checked_eq (ok : checkedSources slots scheduled f ends i ≠ []) :
    checkedSources slots scheduled f ends i = sources f ends i := by
  unfold checkedSources at ok ⊢
  dsimp only at ok ⊢
  split <;> simp_all

def state : List Nat → SlotState
  | [] => .unresolved
  | first :: rest => .fromOrigins first rest

@[inline] def active (f : Frame) (ends : List Nat) (i : Nat) :=
  let slot := f[i]?.getD .vacant
  -- Skip inactive slots before constructing parents. Inline the list and its first test together.
  slot.isRead && (inline ((inline slot.parents).any ends.contains) && !ends.contains i)

theorem active_iff :
    active f ends i ↔ (f[i]?.getD .vacant).isRead ∧ (parents f i).any ends.contains ∧ i ∉ ends := by
  simp [active, parents]

def Productive (f : Frame) (ends xs : List Nat) :=
  ∀ i ∈ xs, active f ends i → sources f ends i ≠ []

instance : Decidable (Productive f ends xs) := by unfold Productive; infer_instance

def Relocatable (slots : Array Slot) (scheduled : Bool) (f : Frame) (ends xs : List Nat) :=
  ∀ i ∈ xs, active f ends i → checkedSources slots scheduled f ends i ≠ []

instance : Decidable (Relocatable slots scheduled f ends xs) := by unfold Relocatable; infer_instance

theorem Relocatable.productive (h : Relocatable slots scheduled f ends xs) : Productive f ends xs := by
  intro i mem on
  have ok := h i mem on
  rwa [checked_eq ok] at ok

def update (f : Frame) (ends : List Nat) (i : Nat) : Option SlotState :=
  if active f ends i then some (state (sources f ends i)) else none

def lenders (origin : Nat → Option (LoanOrigin String)) (windows : List Nat) :=
  Std.HashSet.ofList (windows.flatMap fun i => ((origin i).map (·.roots)).getD [])

/-- Compute the ending names only once, when an active reader survives. -/
@[noinline] def endingNames (ends : List Nat) (name : Nat → String) :=
  Thunk.mk fun _ => Std.HashSet.ofList (ends.map name)

/-- A named lender must outlive the windows that declare it. Rebasing can
    retire intermediate projections but cannot erase that dependency. -/
def retained? (name : Nat → String) (origin : Nat → Option (LoanOrigin String))
    (f : Frame) (ends windows : List Nat) (known := lenders origin windows) : Option Nat := Id.run do
  if windows.isEmpty || !ends.any (fun j => known.contains (name j)) then return none
  let ended := Std.HashSet.ofList ends
  let names := endingNames ends name
  return windows.find? fun i => f[i]!.isRead && !ended.contains i &&
    (origin i).any fun roots => roots.roots.any names.get.contains

end WindowOrigins
end Vive.Core
