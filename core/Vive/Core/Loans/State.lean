-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet.Lemmas
import Vive.Core.IR.LoanOrigin

namespace Vive.Core

/-- A local read loan retains its immediate source until the local is dropped.
    Incoming borrowed parameters are live for the entire call. -/
inductive SlotState where
  | vacant | live | maybeScalar
  | partitioned (roots : List Nat) (resource : Bool)
  | child (owner first : Nat)
  | loan (origin : LoanOrigin Nat (Option Nat))
  /-- The empty set of possible lenders in the frame lattice. A
      checked release establishes a nonempty set for each rebase. -/
  | unresolved
  deriving DecidableEq, Inhabited

/-- Control-flow joins commonly see the same immutable loan on both edges. -/
instance : BEq SlotState := ⟨fun a b =>
  withPtrEq a b (fun _ => decide (a = b)) (by intro h; simp [h])⟩

@[match_pattern] abbrev SlotState.borrowed (parent : Nat) (field : Option Nat := none) : SlotState :=
  .loan (.exact parent field)
@[match_pattern] abbrev SlotState.alternatives (first second : Nat) (rest : List Nat) : SlotState :=
  .loan (.alternatives first second rest)
@[match_pattern] abbrev SlotState.paired (left right : Nat) : SlotState := .loan (.product left right)

def SlotState.origin? : SlotState → Option Nat
  | .borrowed origin _ => some origin
  | _ => none

def SlotState.parents : SlotState → List Nat
  | .loan roots => roots.roots
  | .child owner _ => [owner]
  | .partitioned roots _ => roots
  | _ => []

def SlotState.retains (state : SlotState) (origin : Nat) : Bool :=
  match state with
  | .loan roots => roots.contains origin
  | .child owner _ => origin == owner
  | .partitioned roots _ => roots.contains origin
  | _ => false

def SlotState.hasLoan (slots : Array SlotState) (origin : Nat) : Bool :=
  slots.any (·.retains origin)

def SlotState.fromOrigins (first : Nat) (others : List Nat) (field : Option Nat := none) : SlotState :=
  .loan (.choices first others field)

def SlotState.isRead : SlotState → Bool
  | .borrowed .. | .child .. | .alternatives .. | .unresolved => true
  | _ => false

theorem SlotState.mem_parents (state : SlotState) :
    i ∈ state.parents ↔ state.retains i = true := by
  cases state <;> simp [parents,retains,List.contains_iff_mem]
  rename_i origin
  cases origin <;> simp [LoanOrigin.roots,or_assoc,List.contains_iff_mem]

/-- Immediate parents in frame order, with each valid slot retained once. -/
def SlotState.orderedParents (size : Nat) (parents : List Nat) :=
  match parents with
  | [] => []
  | [p] => if p < size then [p] else []
  | _ => ((Std.HashSet.ofList parents).toList.filter (· < size)).mergeSort

theorem SlotState.mem_orderedParents : i ∈ orderedParents size ps ↔ i ∈ ps ∧ i < size := by
  unfold orderedParents
  split
  · simp
  · split <;> simp_all
  · simp [Std.HashSet.mem_toList,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList]

/-- Both incoming states must be live read loans. Slot order gives their
    union a canonical representation independent of predecessor order. -/
def SlotState.joinReads? (left right : SlotState) (size : Nat) : Option SlotState :=
  if left.isRead && right.isRead then
    match orderedParents size (left.parents ++ right.parents) with
    | [] => none
    | first :: rest => some (fromOrigins first rest)
  else none

private theorem SlotState.fromOrigins_retains (first : Nat) (rest : List Nat) :
    (fromOrigins first rest).retains i = true ↔ i ∈ first :: rest := by
  cases rest <;> simp [fromOrigins, LoanOrigin.choices, retains, or_assoc]

/-- At a merge, exactly the live immediate parents from both predecessor
    states remain protected. The slot table bounds every valid parent index. -/
theorem SlotState.joinReads_retains (merged : joinReads? left right size = some joined)
    (valid : i < size) : joined.retains i = true ↔ left.retains i = true ∨ right.retains i = true := by
  unfold joinReads? at merged
  split at merged
  · generalize members : orderedParents size (left.parents ++ right.parents) = parents at merged
    cases parents with
    | nil => simp at merged
    | cons first rest =>
      have eq : fromOrigins first rest = joined := Option.some.inj merged
      rw [← eq, fromOrigins_retains, ← members]
      simp [mem_orderedParents,valid,mem_parents]

  · contradiction

/-- Answer a group of loan checks against one frame. -/
structure LoanRoots where
  contains : Nat → Bool

def SlotState.loanRoots (s : Array SlotState) (_queries : List Nat) : LoanRoots :=
  ⟨SlotState.hasLoan s⟩

private def collectParents (roots : Std.HashSet Nat) (s : SlotState) :=
  roots.insertMany s.parents

-- A single check needs no index. Multiple checks share one set of surviving parents.
private def loanRoots (s : Array SlotState) (queries : List Nat) : LoanRoots :=
  if queries.tail.isEmpty then ⟨SlotState.hasLoan s⟩ else ⟨(s.foldl collectParents {}).contains⟩

@[csimp] private theorem loanRoots_eq : SlotState.loanRoots = loanRoots := by
  funext s queries
  unfold SlotState.loanRoots loanRoots
  split
  · rfl
  · apply congrArg LoanRoots.mk
    funext i
    have all (xs : List SlotState) (roots : Std.HashSet Nat) :
        i ∈ xs.foldl collectParents roots ↔ i ∈ roots ∨ xs.any (·.retains i) := by
      induction xs generalizing roots with
      | nil => simp
      | cons x xs ih => simp [ih,collectParents,SlotState.mem_parents,or_assoc]
    apply Bool.eq_iff_iff.mpr
    simpa [SlotState.hasLoan] using (all s.toList {}).symm

/-- A source can have several simultaneous readers, and each reader can
    project a field, a word subspan, or another read loan. -/
inductive BorrowPath (slots : Array SlotState) : Nat → Nat → Prop
  | direct (edge : slots[child]? = some (.borrowed parent field)) : BorrowPath slots parent child
  | extend (path : BorrowPath slots root parent) (edge : slots[child]? = some (.borrowed parent field)) :
      BorrowPath slots root child

/-- Checking only immediate children suffices at a mutation, move or drop:
    a live descendant keeps the root protected at every nesting depth. -/
theorem BorrowPath.protects_root (path : BorrowPath slots root child) :
    SlotState.hasLoan slots root = true := by
  induction path with
  | direct edge =>
    exact Array.any_eq_true'.mpr ⟨_, Array.mem_of_getElem? edge, by simp [SlotState.retains]⟩
  | extend _ _ ih => exact ih

/-- Every possible immediate parent of a shared result stays protected while
    the result is live. A projection of that result also retains the result. -/
theorem SlotState.alternatives_protect {slots : Array SlotState} {child : Nat}
    (held : slots[child]? = some (.alternatives first second more))
    (parent : origin ∈ first :: second :: more) : hasLoan slots origin = true := by
  apply Array.any_eq_true'.mpr
  refine ⟨_, Array.mem_of_getElem? held, ?_⟩
  simpa [SlotState.retains, List.mem_cons, or_assoc] using parent

end Vive.Core
