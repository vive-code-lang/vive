-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Init

/-! Compute longest prerequisite paths by memoized depth-first traversal.
    A cursor suspends at the first outstanding prerequisite. Finishing the
    child supplies its height directly to the waiting cursor. -/
namespace Vive.ControlFlow.Levels

structure Cursor (α : Type) where
  pc : Nat
  pending : List α
  height : Nat := 0

@[inline] def Cursor.advance (c : Cursor α) (child : Nat) (cost := 1) :=
  {c with pending := c.pending.tail, height := max c.height (child+cost)}

@[inline] def resume (tail : List (Cursor α)) (height : Nat) (cost : Nat → Nat := fun _ => 1) :=
  match tail with | [] => [] | c::rest => c.advance height (cost c.pc) :: rest

def remaining : List (Cursor α) → Nat
  | [] => 0
  | c :: rest => c.pending.length + 1 + remaining rest

private theorem fewer (xs : List (Cursor α)) (h cost) : remaining (resume xs h cost) ≤ remaining xs := by
  cases xs <;> simp [resume,remaining,Cursor.advance,List.length_tail]

abbrev Table := Array Nat

theorem consumed {marks : Table} (hit : marks[i]? = some 0) :
    (marks.set i 1 (Array.getElem?_eq_some_iff.mp hit).1).count 0 < marks.count 0 := by
  obtain ⟨h,hf⟩ := Array.getElem?_eq_some_iff.mp hit
  have pos : 0 < marks.count 0 := Array.count_pos_iff.mpr (hf ▸ Array.getElem_mem h)
  rw [Array.count_set,hf]
  simp
  omega

private theorem publish (marks : Table) (i h) : (marks.setIfInBounds i (h+2)).count 0 ≤ marks.count 0 := by
  unfold Array.setIfInBounds
  split
  · rw [Array.count_set]; simp
  · exact Nat.le_refl _

private theorem together {i i' j j' : Nat} (a : i' ≤ i) (b : j' < j) : Prod.Lex (· < ·) (· < ·) (i',j') (i,j) := by
  rcases Nat.lt_or_eq_of_le a with lt | rfl
  · exact .left _ _ lt
  · exact .right _ b

variable (deps : Nat → List α) (find : α → Option Nat)

/-- Table entries encode unseen (0), active (1) or a completed level plus two. -/
@[specialize deps find cost] def walk (stack : List (Cursor α)) (marks : Table)
    (cost : Nat → Nat := fun _ => 1) : Option Table :=
  match stack with
  | [] => some marks
  | c :: rest =>
    match pending : c.pending with
    | [] => walk (resume rest c.height cost) (marks.setIfInBounds c.pc (c.height+2)) cost
    | n :: _ =>
      match find n with
      | none => none
      | some child =>
        match h : marks[child]? with
        | none | some 1 => none
        | some 0 => walk (⟨child,deps child,0⟩ :: c :: rest) (marks.set child 1 (Array.getElem?_eq_some_iff.mp h).1) cost
        | some (height+2) => walk (c.advance height (cost c.pc) :: rest) marks cost
termination_by (marks.count 0,remaining stack)
decreasing_by
  · apply together (publish ..)
    have := fewer rest c.height cost
    simp only [remaining]
    omega
  · exact Prod.Lex.left _ _ (consumed h)
  · apply Prod.Lex.right
    simp [remaining,Cursor.advance,pending]

@[specialize deps find cost] def visit (start : Nat) (marks : Table)
    (cost : Nat → Nat := fun _ => 1) : Option Table :=
  match h : marks[start]? with
  | none | some 1 => none
  | some 0 => walk deps find [⟨start,deps start,0⟩] (marks.set start 1 (Array.getElem?_eq_some_iff.mp h).1) cost
  | some (_+2) => some marks

@[specialize deps find cost] def scan (marks : Table) (start size : Nat)
    (cost : Nat → Nat := fun _ => 1) : Option Table :=
  match size with
  | 0 => some marks
  | k+1 => do scan (← visit deps find start marks cost) (start+1) k cost

/-- A terminal node has level zero. A dependent adds its own cost to
    the deepest prerequisite, counting one edge by default. -/
@[inline] def solve (size : Nat) (cost : Nat → Nat := fun _ => 1) : Option (Array Nat) := do
  let marks ← scan deps find (Array.replicate size 0) 0 size cost
  return marks.map (·-2)

end Vive.ControlFlow.Levels
