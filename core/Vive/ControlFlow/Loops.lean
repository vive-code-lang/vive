-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ControlFlow

namespace Vive.ControlFlow

/-- Reachable nodes have a nonempty preorder interval in the dominator tree. -/
private structure Dominance where
  first : Array Nat
  stop : Array Nat

@[inline] private def Dominance.dominates (d : Dominance) (a b : Nat) : Bool :=
  d.first[a]! ≤ d.first[b]! && d.first[b]! < d.stop[a]!

private def dominance (edges : Array (List Nat)) (layout : Layout edges) (preds : Array (List Nat)) : Dominance := Id.run do
  let n := edges.size
  let idom := immediateDominators edges preds 0
  -- A dominator precedes its descendants in reverse postorder.
  -- Count subtrees from the leaves, then reserve a contiguous span
  -- for each child from the next free position in its parent.
  let descendants := layout.order.foldr (init := Array.replicate n 0) fun b counts =>
    if b == 0 then counts else
    let width := counts[b]! + 1
    counts.modify idom[b]! (· + width)
  let mut first := Array.replicate n 0
  -- Before visiting a block, its cell counts descendants. Afterwards
  -- the cell is the next free position in the block's interval.
  let mut stop := descendants.set! 0 1
  for b in layout.order do
    if b == 0 then continue
    let parent := idom[b]!
    let lo := stop[parent]!
    let endAt := lo + 1 + stop[b]!
    first := first.set! b lo
    stop := (stop.set! parent endAt).set! b (lo+1)
  return ⟨first,stop⟩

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
  -- A dominance backedge points backward in reverse postorder.
  -- The remaining backward edges may belong to irreducible cycles.
  let mut backward := #[]
  for a in layout.order do
    let rank := layout.position a
    for b in edges[a]! do
      if layout.position b ≤ rank then backward := backward.push (a,b)
  if backward.isEmpty then return {}
  let mut preds := Array.replicate edges.size ([] : List Nat)
  for a in layout.order do
    for b in edges[a]! do preds := preds.modify b (a :: ·)
  let dom := dominance edges layout preds
  let mut latches := Array.replicate edges.size ([] : List Nat)
  let mut residual := false
  for (a,b) in backward do
    if dom.dominates b a then latches := latches.modify b (a :: ·)
    else residual := true
  let n := edges.size
  let mut links := Array.range n
  let mut owner := Array.replicate n n
  let mut minima := Array.range n
  let mut beginAt := Array.replicate n ([] : List Nat)
  let mut parents := Array.replicate edges.size (none : Option Nat)
  let mut children := Array.replicate edges.size (#[] : Array Nat)
  let mut headers := #[]
  for head in layout.order.reverse do
    let mut pending := latches[head]!
    if pending.isEmpty then continue
    headers := headers.push head
    owner := owner.set! head head
    let mut low := head
    while true do
      let b :: rest := pending | break
      pending := rest
      let (block, compressed) := representative links b
      links := compressed
      if block == head then continue
      links := links.set! block head
      -- A contracted child already knows its earliest original block.
      low := min low minima[block]!
      if owner[block]! == block then
        parents := parents.set! block (some head)
        children := children.modify head (·.push block)
      else
        owner := owner.set! block head
      pending := preds[block]! ++ pending
    minima := minima.set! head low
    beginAt := beginAt.modify low (head :: ·)
  -- Insert each child at its earliest original block. Siblings and their
  -- intervening statements stay in source order, and a nested loop becomes
  -- one contiguous interval even when its original block numbers interleave.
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
