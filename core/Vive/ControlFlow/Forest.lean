-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Init

namespace Vive.ControlFlow

namespace Forest

abbrev Graph := Array (List Nat)
/-- Nonnegative entries discover a site. Negative entries finish it. -/
abbrev Stack := List Int

theorem consumed {seen : Array Bool} (hit : seen[i]? = some false) :
    (seen.set i true (Array.getElem?_eq_some_iff.mp hit).1).count false + 1 = seen.count false := by
  obtain ⟨h,hf⟩ := Array.getElem?_eq_some_iff.mp hit
  have pos : 0 < seen.count false := Array.count_pos_iff.mpr (hf ▸ Array.getElem_mem h)
  rw [Array.count_set, hf]
  simp
  omega

@[inline] def push (succ : List Nat) (pc : Nat) (rest : Stack) :=
  succ.foldl (fun s dst => Int.ofNat dst :: s) (Int.negSucc pc :: rest)

/-- Each discovered node puts a leave marker below its children.
    The returned list is in decreasing finish order. -/
def walk (edges : Graph) (seen : Array Bool) (stack : Stack) (finished : List Nat) : Option (Array Bool × List Nat) :=
  match stack with
  | [] => some (seen,finished)
  | .negSucc pc :: rest => walk edges seen rest (pc::finished)
  | .ofNat pc :: rest =>
    match h : seen[pc]? with
    | none => none
    | some true => walk edges seen rest finished
    | some false =>
      let seen := seen.set pc true (Array.getElem?_eq_some_iff.mp h).1
      walk edges seen (push edges[pc]! pc rest) finished
termination_by (seen.count false, stack.length)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · have less := consumed h
    exact Prod.Lex.left _ _ (by omega)

/-- Reverse postorder of the vertices reachable from one root. The walk
    rejects an absent root or a dangling edge from a reached vertex. -/
def order? (edges : Graph) (root : Nat) : Option (List Nat) :=
  (walk edges (Array.replicate edges.size false) [.ofNat root] []).map (·.2)

def gather (edges : Graph) (roots : List Nat) (seen : Array Bool) (trees : List (List Nat)) : Option (List (List Nat)) := do
  match roots with
  | [] => return trees
  | root :: rest =>
    if ←seen[root]? then return ← gather edges rest seen trees
    let (seen,tree) ← walk edges seen [.ofNat root] []
    gather edges rest seen (tree::trees)

end Forest

/-- Depth-first trees in decreasing finish order. The explicit stack handles
    cycles and long paths without consuming the host call stack. -/
def finishForest (edges : Array (List Nat)) (roots : List Nat) : Option (List (List Nat)) :=
  Forest.gather edges roots (Array.replicate edges.size false) []

def transpose (edges : Array (List Nat)) : Array (List Nat) := Id.run do
  let mut incoming := Array.replicate edges.size []
  for h : pc in [:edges.size] do
    for dst in edges[pc] do incoming := incoming.modify dst (pc :: ·)
  return incoming

/-- Kosaraju's algorithm, ordered so that the dependencies of each component
    have already been visited. Includes vertices disconnected from entry. -/
def components? (edges : Array (List Nat)) : Option (List (List Nat)) := do
  let order ← finishForest edges (List.range edges.size)
  finishForest (transpose edges) order.flatten

end Vive.ControlFlow
