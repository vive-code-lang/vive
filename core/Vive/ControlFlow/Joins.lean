-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap

namespace Vive.ControlFlow

private structure Link where
  parent : Nat
  jump : Nat
  depth : Nat
  /-- Depth at the jump target. -/
  start : Nat
  deriving Inhabited

/-- With one extra pointer per block, merge equal jumps under the new
    edge. Each depth has a fixed jump length of the form 2^k − 1. -/
private def Link.below (tree : Std.HashMap Nat Link) (parent : Nat) : Link :=
  let p := tree[parent]!
  let j := tree[p.jump]!
  let (jump,start) := if p.depth - p.start == j.depth - j.start then (j.jump,j.start) else (parent,p.depth)
  ⟨parent,jump,p.depth + 1,start⟩

/-- At equal depth, different jump targets lie strictly below the nearest
    common ancestor. If the targets coincide, take just the parent edge. -/
private def Link.common (tree : Std.HashMap Nat Link) (left right : Nat) : Nat := Id.run do
  let mut a := left
  let mut b := right
  while a != b do
    let x := tree[a]!
    let y := tree[b]!
    if x.depth > y.depth then
      a := if x.start ≥ y.depth then x.jump else x.parent
    else if y.depth > x.depth then
      b := if y.start ≥ x.depth then y.jump else y.parent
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
def acyclicJoins? (stop first budget : Nat) (next : Nat → List Nat) : Option (Nat → Nat) :=
  let exit : Link := ⟨stop,stop,0,0⟩
  let rec walk (tree : Std.HashMap Nat Link) (remaining : Nat) (stack : List Visit) : Option (Nat → Nat) :=
    match stack with
    | [] => some fun pc => (tree.getD pc exit).parent
    | .enter pc :: rest =>
      match tree.getThenInsertIfNew? pc exit with
      | (some l,t) => if l.depth == 0 then none else walk t remaining rest
      | (none,t) =>
        match remaining with
        | 0 => none
        | n+1 =>
          if pc ≥ stop then none else
          let edges := next pc
          walk t n (edges.foldl (fun s q => .enter q :: s) (.finish pc edges :: rest))
    | .finish pc edges :: rest =>
      let parent := match edges with
        | [] => stop
        | dst :: more => more.foldl (Link.common tree) dst
      walk (tree.insert pc (Link.below tree parent)) remaining rest
  termination_by (remaining,stack.length)
  walk (({} : Std.HashMap Nat Link).insert stop exit) budget [.enter first]

end Vive.ControlFlow
