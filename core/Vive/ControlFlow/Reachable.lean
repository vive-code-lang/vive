-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Init

namespace Vive.ControlFlow

/-- Expand each unmarked block in depth-first order. A fresh visit decreases
    the number of unmarked blocks. A repeat only shortens the worklist. -/
@[specialize] def visitIndexed (index : α → Nat) (successors : α → Option (List α)) (live : Array Bool) :
    List α → Except α (Array Bool)
  | [] => .ok live
  | pc::rest =>
    if bound : index pc < live.size then
      if live[index pc] then visitIndexed index successors live rest
      else match successors pc with
        | none => .error pc
        | some next => visitIndexed index successors (live.set (index pc) true) (next ++ rest)
    else .error pc
termination_by pending => (live.count false,pending.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · apply Prod.Lex.left
    have off : live[index pc] = false := Bool.eq_false_iff.mpr (by assumption)
    have pos : 0 < live.count false := Array.count_pos_iff.mpr (off ▸ Array.getElem_mem bound)
    simp [Array.count_set,off]
    omega

/-- Test a predicate on reachable states using one mark per state. The index
    must distinguish states and accepted states must fit inside the mask. -/
@[inline] def allIndexed (size : Nat) (index : α → Nat) (roots : List α)
    (successors : α → List α) (accepts : α → Bool) : Bool :=
  let next x := if accepts x then some (successors x) else none
  (visitIndexed index next (Array.replicate size false) roots).isOk

/-- On a block graph its vertex label already indexes the visited mask. -/
@[inline] def visitWith (successors : Nat → Option (List Nat)) := visitIndexed id successors

/-- The first rejected or out-of-bounds block ends the traversal. -/
@[inline] def reachableWith (size : Nat) (successors : Nat → Option (List Nat)) :=
  visitWith successors (Array.replicate size false) [0]

@[inline] def visit (successors : Nat → List Nat) := visitWith (fun i => some (successors i))

/-- Mark each block reachable from entry zero in the supplied successor graph.
    An edge outside the procedure returns its invalid target. -/
@[inline] def reachable (size : Nat) (successors : Nat → List Nat) :=
  visit successors (Array.replicate size false) [0]

end Vive.ControlFlow
