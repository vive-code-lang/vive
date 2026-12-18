-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Loans.Search
import Vive.Core.IR.Slot
import Vive.Core.DeferredIndex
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

abbrev Productive (f : Frame) (ends xs : List Nat) (found : Nat → List Nat := sources f ends) :=
  ∀ i ∈ xs, active f ends i → found i ≠ []

abbrev Relocatable (slots : Array Slot) (scheduled : Bool) (f : Frame) (ends xs : List Nat) :=
  Productive f ends xs (checkedSources slots scheduled f ends)

theorem Relocatable.productive (h : Relocatable slots scheduled f ends xs) : Productive f ends xs := by
  intro i mem on
  have ok := h i mem on
  rwa [checked_eq ok] at ok

def update (f : Frame) (ends : List Nat) (i : Nat) : Option SlotState :=
  if active f ends i then some (state (sources f ends i)) else none

abbrev Edit (f : Frame) := Option {out : Frame // out.size = f.size}

@[inline] def image (v : Edit f) := (v.getD ⟨f,rfl⟩).val

/-- Revisit a surviving descriptor only when a parent expires. Resolve
    each edit against the original frame, including repeated slots. -/
@[inline] def rebase (f : Frame) (ends : List Nat) (select : Nat → SlotState) (prior : Edit f) (i : Nat) : Edit f :=
  if active f ends i then
    let out := prior.getD ⟨f,rfl⟩
    some ⟨out.val.set! i (select i),by simpa [Array.set!] using out.property⟩
  else prior

/-- Read the eligible slots only when an instruction ends a loan. -/
@[inline] def sweep (ends : List Nat) (windows : Unit → List Nat) (step : Edit f → Nat → Edit f) :=
  if ends.isEmpty then none else (windows ()).foldl step none

def lenders (origin : Nat → Option (LoanOrigin String)) (windows : List Nat) :=
  Std.HashSet.ofList (windows.flatMap fun i => ((origin i).map (·.roots)).getD [])

/-- A named lender must outlive the windows that declare it. Rebasing can
    retire intermediate projections but cannot erase that dependency. -/
def retained? (name : Nat → String) (origin : Nat → Option (LoanOrigin String))
    (f : Frame) (ends windows : List Nat) (known := lenders origin windows) : Option Nat := Id.run do
  if known.isEmpty || !ends.any (fun j => known.contains (name j)) then return none
  let ended := Std.HashSet.ofList ends
  let names := deferredIndex fun _ => Std.HashSet.ofList (ends.map name)
  return windows.find? fun i => f[i]!.isRead && !ended.contains i &&
    (origin i).any fun roots => roots.roots.any names.get.contains

end WindowOrigins
end Vive.Core
