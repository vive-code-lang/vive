-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ControlFlow.Forest

namespace Vive.ControlFlow

private structure Link where
  parent : Nat
  jump : Nat
  depth : Nat
  deriving Inhabited

/-- With one extra pointer per block, merge equal jumps under the new
    edge. Each depth has a fixed jump length of the form 2^k − 1. -/
private def Link.below (tree : Array Link) (parent : Nat) : Link :=
  let p := tree[parent]!
  let j := tree[p.jump]!
  let jump := if p.depth - j.depth == j.depth - tree[j.jump]!.depth then j.jump else parent
  ⟨parent,jump,p.depth + 1⟩

/-- At equal depth, different jump targets lie strictly below the nearest
    common ancestor. If the targets coincide, take just the parent edge. -/
private def Link.common (tree : Array Link) (left right : Nat) : Nat := Id.run do
  let mut a := left
  let mut b := right
  while a != b do
    let x := tree[a]!
    let y := tree[b]!
    if x.depth > y.depth then
      a := if tree[x.jump]!.depth ≥ y.depth then x.jump else x.parent
    else if y.depth > x.depth then
      b := if tree[y.jump]!.depth ≥ x.depth then y.jump else y.parent
    else if x.jump == y.jump then
      a := x.parent
      b := y.parent
    else
      a := x.jump
      b := y.jump
  return a

/-- In finish order, the immediate postdominator is the nearest common
    ancestor of the successors. If one is unfinished the projection has
    a cycle. Unreachable sites and terminal blocks use the synthetic exit. -/
def acyclicJoins? (edges : Array (List Nat)) (root : Nat) : Option (Array Nat) := do
  let order ← Forest.order? edges root
  let exit := edges.size
  let mut tree := Array.replicate (exit+1) (⟨exit,exit,0⟩ : Link)
  for pc in order.reverse do
    let mut parent := exit
    if let dst :: more := edges[pc]! then
      guard (tree[dst]!.depth != 0)
      parent := dst
      for other in more do
        guard (tree[other]!.depth != 0)
        parent := Link.common tree parent other
    tree := tree.set! pc (Link.below tree parent)
  return tree.pop.map (·.parent)

end Vive.ControlFlow
