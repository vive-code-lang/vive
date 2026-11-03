-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ControlFlow

namespace Vive.ControlFlow

/-- Immediate dominators and preorder intervals of their tree. Only reachable
    nodes have nonempty intervals. -/
structure Dominance where
  immediate : Array Nat
  first : Array Nat
  stop : Array Nat

@[inline] def Dominance.dominates (d : Dominance) (a b : Nat) : Bool :=
  d.first[a]! ≤ d.first[b]! && d.first[b]! < d.stop[a]!

private def intersect (layout : Layout edges) (idom : Array Nat) (a b : Nat) : Nat := Id.run do
  let mut x := a
  let mut y := b
  while x != y do
    if layout.position x > layout.position y then x := idom[x]! else y := idom[y]!
  return x

private def dominance (layout : Layout edges) (preds : Array (List Nat)) : Dominance := Id.run do
  let n := preds.size
  let mut idom := (Array.replicate n n).set! 0 0
  let mut changed := true
  while changed do
    changed := false
    for i in [1:layout.order.size] do
      let b := layout.order[i]!
      let mut common := n
      for a in preds[b]! do
        if idom[a]! != n then
          common := if common == n then a else intersect layout idom common a
      if common != idom[b]! then
        idom := idom.set! b common
        changed := true
  let mut children := Array.replicate n ([] : List Nat)
  for b in layout.order do
    if b != 0 then children := children.modify idom[b]! (b :: ·)
  let mut first := Array.replicate n 0
  let mut stop := Array.replicate n 0
  let mut next := 0
  let mut stack := [(0, false)]
  while true do
    let (b, leaving) :: rest := stack | break
    if leaving then
      stop := stop.set! b next
      stack := rest
    else
      first := first.set! b next
      next := next + 1
      stack := children[b]!.foldl (fun s c => (c, false) :: s) ((b, true) :: rest)
  return ⟨idom, first, stop⟩

structure NaturalLoop where
  header : Nat
  blocks : Array Nat
  parent : Option Nat := none
  children : Array Nat := #[]
  deriving Inhabited

structure LoopForest where
  loops : Array NaturalLoop := #[]
  irreducible : Array (Array Nat) := #[]
  reachable : Array Nat := #[]
  deriving Inhabited

/-- Removing a dominance backedge leaves the original DFS tree intact: its
    target is an ancestor. Thus the same finishing order serves the transpose
    walk that finds cycles in the residual graph. -/
private def residualCycles (order : Array Nat) (preds : Array (List Nat)) (dom : Dominance) :
    Array (Array Nat) := Id.run do
  let mut seen := Array.replicate preds.size false
  let mut cycles := #[]
  for root in order do
    if seen[root]! then continue
    let mut component := #[]
    let mut pending := [root]
    while true do
      let b :: rest := pending | break
      pending := rest
      if seen[b]! then continue
      seen := seen.set! b true
      component := component.push b
      for a in preds[b]! do
        unless dom.dominates b a do pending := a :: pending
    -- Every self-edge was a dominance backedge.
    if component.size > 1 then cycles := cycles.push (component.qsort (· < ·))
  return cycles

/-- Discover natural loops independent of source order. The predecessor walk
    stops at the dominating header, merging all latches at that header. -/
def LoopForest.discover (edges : Array (List Nat)) : LoopForest := Id.run do
  let some layout := reversePostorder? edges | return {}
  let backward := fun a b => layout.position b ≤ layout.position a
  unless layout.order.any (fun a => edges[a]!.any (backward a)) do return {}
  let mut preds := Array.replicate edges.size ([] : List Nat)
  for a in layout.order do
    for b in edges[a]! do preds := preds.modify b (a :: ·)
  let dom := dominance layout preds
  let mut latches := Array.replicate edges.size ([] : List Nat)
  let mut residual := false
  for a in layout.order do
    for b in edges[a]! do
      if dom.dominates b a then latches := latches.modify b (a :: ·)
      else if backward a b then residual := true
  let mut seen := Array.replicate edges.size edges.size
  let mut parents := Array.replicate edges.size (none : Option Nat)
  let mut children := Array.replicate edges.size (#[] : Array Nat)
  let mut loops := #[]
  for head in layout.order.reverse do
    let mut pending := latches[head]!
    if pending.isEmpty then continue
    seen := seen.set! head head
    let mut blocks := #[head]
    while true do
      let b :: rest := pending | break
      pending := rest
      if seen[b]! == head then continue
      seen := seen.set! b head
      blocks := blocks.push b
      if !latches[b]!.isEmpty && parents[b]!.isNone then
        parents := parents.set! b (some head)
        children := children.modify head (·.push b)
      pending := preds[b]! ++ pending
    loops := loops.push ({ header := head, blocks := blocks.qsort (· < ·) } : NaturalLoop)
  return ⟨loops.map (fun l => {l with parent := parents[l.header]!, children := children[l.header]!}),
    if residual then residualCycles layout.order preds dom else #[], layout.order⟩

end Vive.ControlFlow
