-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap

namespace Vive.ControlFlow

private structure Link where
  parent : Nat
  jump : Nat
  depth : Nat
  deriving Inhabited

/-- With one extra pointer per block, merge equal jumps under the new
    edge. Each depth has a fixed jump length of the form 2^k − 1. -/
private def Link.below (tree : Std.HashMap Nat Link) (parent : Nat) : Link :=
  let p := tree[parent]!
  let j := tree[p.jump]!
  let jump := if p.depth - j.depth == j.depth - tree[j.jump]!.depth then j.jump else parent
  ⟨parent,jump,p.depth + 1⟩

/-- At equal depth, different jump targets lie strictly below the nearest
    common ancestor. If the targets coincide, take just the parent edge. -/
private def Link.common (tree : Std.HashMap Nat Link) (left right : Nat) : Nat := Id.run do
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

private inductive Visit where
  | enter (pc : Nat)
  | finish (site : Nat) (edges : List Nat)

/-- Compute immediate postdominators in one depth-first walk. A site
    at depth zero is still on the path. The synthetic exit at `stop`
    is also the default for sites outside the projection. -/
def acyclicJoins? (stop first budget : Nat) (next : Nat → List Nat) : Option (Nat → Nat) := do
  let exit : Link := ⟨stop,stop,0⟩
  let mut tree := ({} : Std.HashMap Nat Link).insert stop exit
  let mut stack := [Visit.enter first]
  repeat
    let visit :: rest := stack | break
    stack := rest
    match visit with
    | .enter pc =>
      let (old,updated) := tree.getThenInsertIfNew? pc exit
      tree := updated
      if let some link := old then
        guard (link.depth != 0)
      else
        guard (pc < stop && tree.size ≤ budget+1)
        let edges := next pc
        stack := edges.foldl (fun s q => .enter q :: s) (.finish pc edges :: rest)
    | .finish pc edges =>
      let parent := match edges with
        | [] => stop
        | dst :: more => more.foldl (Link.common tree) dst
      tree := tree.insert pc (Link.below tree parent)
  return fun pc => (tree.getD pc exit).parent

end Vive.ControlFlow
