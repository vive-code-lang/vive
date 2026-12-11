-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet.Basic

/-! Depth-first traversal with postorder emission. A frame holds the
    vertex being expanded and the siblings to inspect after emitting it. -/
namespace Vive.Analysis.Postorder

variable {α : Type} [BEq α] [Hashable α]

@[specialize children] def walk (children : α → Except String (List α)) (pending : List α)
    (stack : List (α × List α)) (finished active : Std.HashSet α) (result : Array α) (cyclic : Bool) :
    Option (Except String (List α × Bool)) :=
  match pending with
  | [] =>
    match stack with
    | [] => some (.ok (result.toList,cyclic))
    | (x,rest) :: outer => walk children rest outer (finished.insert x) (active.erase x) (result.push x) cyclic
  | x :: rest =>
    if finished.contains x then walk children rest stack finished active result cyclic
    else if active.contains x then walk children rest stack finished active result true
    else match children x with
      | .ok next => walk children next ((x,rest) :: stack) finished (active.insert x) result cyclic
      | .error why => some (.error why)
partial_fixpoint

/-- Emit each vertex after visiting its children. Mark a cycle when
    a child is already on the path to its parent. -/
@[inline] def ofRoots (roots : List α) (children : α → Except String (List α)) : Except String (List α × Bool) :=
  (walk children roots [] {} {} #[] false).getD (.error "")

end Vive.Analysis.Postorder
