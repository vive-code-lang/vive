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
  /-- Positions in the shared depth-first ordering of loop members. -/
  first : Nat
  stop : Nat
  private body : Thunk (Array Nat) := Thunk.mk fun _ => #[]
  parent : Option Nat := none
  children : Array Nat := #[]

instance : Inhabited NaturalLoop := ⟨{header := 0, first := 0, stop := 0}⟩

@[inline] def NaturalLoop.covers (loop : NaturalLoop) (rank : Nat) : Bool :=
  loop.first ≤ rank && rank < loop.stop

@[inline] def NaturalLoop.blocks (loop : NaturalLoop) : Array Nat := loop.body.get

structure LoopForest where
  loops : Array NaturalLoop := #[]
  irreducible : Array (Array Nat) := #[]
  reachable : Array Nat := #[]
  /-- Innermost header, or the graph size for blocks outside a natural loop. -/
  owner : Array Nat := #[]
  /-- Canonical order and its inverse. A loop occupies one contiguous range. -/
  order : Array Nat := #[]
  rank : Array Nat := #[]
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

/-- Contract completed children during the enclosing loop's predecessor walk. -/
private def representative (links : Array Nat) (block : Nat) : Nat × Array Nat := Id.run do
  let mut root := block
  while links[root]! != root do root := links[root]!
  let mut links := links
  let mut b := block
  while links[b]! != root do
    let next := links[b]!
    links := links.set! b root
    b := next
  return (root,links)

private def sortedSlice (order : Array Nat) (lo hi : Nat) : Array Nat := Id.run do
  let slice := order.extract lo hi
  for i in [1:slice.size] do
    if slice[i]! < slice[i-1]! then return slice.qsort (· < ·)
  return slice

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
  let n := edges.size
  let mut links := Array.range n
  let mut owner := Array.replicate n n
  let mut direct := Array.replicate n (#[] : Array Nat)
  let mut parents := Array.replicate edges.size (none : Option Nat)
  let mut children := Array.replicate edges.size (#[] : Array Nat)
  let mut headers := #[]
  for head in layout.order.reverse do
    let mut pending := latches[head]!
    if pending.isEmpty then continue
    headers := headers.push head
    owner := owner.set! head head
    direct := direct.modify head (·.push head)
    while true do
      let b :: rest := pending | break
      pending := rest
      let (block, compressed) := representative links b
      links := compressed
      if block == head then continue
      links := links.set! block head
      if owner[block]! == block then
        parents := parents.set! block (some head)
        children := children.modify head (·.push block)
      else
        owner := owner.set! block head
        direct := direct.modify head (·.push block)
      pending := preds[block]! ++ pending
  -- Insert each child at its earliest original block. Siblings and their
  -- intervening statements stay in source order, and a nested loop becomes
  -- one contiguous interval even when its original block numbers interleave.
  let mut minima := Array.range n
  let mut beginAt := Array.replicate n ([] : List Nat)
  for h in headers do
    let low := children[h]!.foldl (fun m c => min m minima[c]!) (direct[h]!.foldl min h)
    minima := minima.set! h low
    beginAt := beginAt.modify low (h :: ·)
  let mut units := Array.replicate (n+1) (#[] : Array (Sum Nat Nat))
  for b in [:n] do
    for h in beginAt[b]! do units := units.modify (parents[h]!.getD n) (·.push (.inr h))
    units := units.modify owner[b]! (·.push (.inl b))
  let mut rank := Array.replicate n n
  let mut first := Array.replicate n 0
  let mut stop := Array.replicate n 0
  let mut order := #[]
  let mut stack := [(n,units[n]!.toList)]
  while true do
    let (h,work) :: rest := stack | break
    match work with
    | [] =>
      if h < n then stop := stop.set! h order.size
      stack := rest
    | .inl b :: more =>
      rank := rank.set! b order.size
      order := order.push b
      stack := (h,more) :: rest
    | .inr child :: more =>
      first := first.set! child order.size
      stack := (child,units[child]!.toList) :: (h,more) :: rest
  let loops := headers.map fun h =>
    let lo := first[h]!
    let hi := stop[h]!
    ⟨h,lo,hi,Thunk.mk (fun _ => sortedSlice order lo hi),parents[h]!,children[h]!⟩
  return ⟨loops,if residual then residualCycles layout.order preds dom else #[],layout.order,owner,order,rank⟩

end Vive.ControlFlow
