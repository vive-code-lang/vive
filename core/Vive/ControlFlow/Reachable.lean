-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Init

namespace Vive.ControlFlow

/-- Expand each unmarked block in depth-first order. A fresh visit decreases
    the number of unmarked blocks. A repeat only shortens the worklist. -/
@[specialize] def visitWith (successors : Nat → Option (List Nat)) (live : Array Bool) :
    List Nat → Except Nat (Array Bool)
  | [] => .ok live
  | pc::rest =>
    if bound : pc < live.size then
      if live[pc] then visitWith successors live rest
      else match successors pc with
        | none => .error pc
        | some next => visitWith successors (live.set pc true) (next ++ rest)
    else .error pc
termination_by pending => (live.count false,pending.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · apply Prod.Lex.left
    have off : live[pc] = false := Bool.eq_false_iff.mpr (by assumption)
    have pos : 0 < live.count false := Array.count_pos_iff.mpr (off ▸ Array.getElem_mem bound)
    simp [Array.count_set,off]
    omega

/-- The first rejected or out-of-bounds block ends the traversal. -/
@[inline] def reachableWith (size : Nat) (successors : Nat → Option (List Nat)) :=
  visitWith successors (Array.replicate size false) [0]

@[inline] def visit (successors : Nat → List Nat) := visitWith (fun i => some (successors i))

/-- Mark each block reachable from entry zero in the supplied successor graph.
    An edge outside the procedure returns its invalid target. -/
@[inline] def reachable (size : Nat) (successors : Nat → List Nat) :=
  visit successors (Array.replicate size false) [0]

end Vive.ControlFlow
