namespace Vive.ControlFlow

/-- Mark each block reachable from entry zero in the supplied successor graph.
    An edge outside the procedure returns its invalid target. -/
@[specialize] def reachable (size : Nat) (successors : Nat → List Nat) : Except Nat (Array Bool) := do
  let mut live := Array.replicate size false
  let mut pending := [0]
  while true do
    let pc :: rest := pending | break
    pending := rest
    let some seen := live[pc]? | throw pc
    unless seen do
      live := live.set! pc true
      pending := successors pc ++ pending
  return live

/-- End each source-order loop after its last reachable backedge. -/
def loopEnds (edges : Array (List Nat)) (live : Array Bool) : Array Nat := Id.run do
  let mut stops := Array.replicate edges.size 0
  for h : src in [:edges.size] do
    if live[src]! then
      for dst in edges[src] do
        if dst ≤ src then stops := stops.set! dst (max stops[dst]! (src+1))
  return stops

private def rankOf (rank : Array Nat) (pc : Nat) := rank[pc]?.getD 0

private def validAt (edges : Array (List Nat)) (order rank : Array Nat) (pc : Nat) : Bool :=
  edges[pc]?.any fun next =>
    (pc :: next).all fun dst => order[rankOf rank dst]? == some dst

/-- A layout starts at the original entry and preserves every emitted edge. -/
structure Layout (edges : Array (List Nat)) where
  order : Array Nat
  private rank : Array Nat
  entry : order[0]? = some 0
  private inverse : ∀ i < order.size, rankOf rank order[i]! = i
  private closed : ∀ pc ∈ order.toList, validAt edges order rank pc = true

def Layout.position (l : Layout edges) (pc : Nat) := rankOf l.rank pc

theorem Layout.source (l : Layout edges) (i : Nat) (inside : i < l.order.size) :
    l.position l.order[i]! = i := l.inverse i inside

theorem Layout.target (l : Layout edges) (emitted : pc ∈ l.order.toList)
    (atPC : edges[pc]? = some next) (taken : dst ∈ next) :
    l.order[l.position dst]? = some dst := by
  have all := l.closed pc emitted
  simp only [validAt,atPC,Option.any_some,List.all_eq_true] at all
  simpa [Layout.position] using all dst (List.mem_cons_of_mem _ taken)

/-- Depth-first trees in decreasing finish order. The explicit stack handles
    cycles and long paths without consuming the host call stack. -/
private def finishForest (edges : Array (List Nat)) (roots : List Nat) : Option (List (List Nat)) := do
  let mut seen := Array.replicate edges.size false
  let mut forest := []
  for root in roots do
    if ← seen[root]? then continue
    let mut stack := [(root,false)]
    let mut finished := []
    while true do
      let (pc,leaving) :: rest := stack | break
      stack := rest
      if leaving then finished := pc :: finished
      else
        let visited ← seen[pc]?
        unless visited do
          seen := seen.set! pc true
          stack := edges[pc]!.foldl (fun rest dst => (dst,false) :: rest) ((pc,true) :: stack)
    forest := finished :: forest
  return forest

/-- Kosaraju's algorithm, ordered so that the dependencies of each component
    have already been visited. Includes vertices disconnected from entry. -/
def components? (edges : Array (List Nat)) : Option (List (List Nat)) := do
  let order ← finishForest edges (List.range edges.size)
  let mut incoming := Array.replicate edges.size []
  for h : pc in [:edges.size] do
    for dst in edges[pc] do incoming := incoming.modify dst (pc :: ·)
  finishForest incoming order.flatten

/-- Reverse postorder puts all edges of an acyclic graph forward, independent
    of source label order. -/
def reversePostorder? (edges : Array (List Nat)) : Option (Layout edges) := do
  let [tree] ← finishForest edges [0] | none
  let order := tree.toArray
  let mut positions := Array.replicate edges.size 0
  for i in [:order.size] do
    positions := positions.set! order[i]! i
  let rank := positions
  if start : order[0]? = some 0 then
    if inverse : (List.range order.size).all (fun i => rankOf rank order[i]! == i) = true then
      if valid : order.toList.all (validAt edges order rank) = true then
        return ⟨order,rank,start,fun i bound => by
          simpa using List.all_eq_true.mp inverse i (List.mem_range.mpr bound),List.all_eq_true.mp valid⟩
  none

/-- Immediate postdominators of an acyclic projection, with a common synthetic
    exit. Original node numbers are preserved. -/
def acyclicJoins? (edges : Array (List Nat)) : Option (Array Nat) := do
  let layout ← ControlFlow.reversePostorder? edges
  let exit := edges.size
  let mut parent := Array.replicate exit exit
  for pc in layout.order.reverse do
    let next := edges[pc]!
    guard (next.all fun dst => layout.position pc < layout.position dst)
    let a :: rest := next | continue
    let mut common := a
    for dst in rest do
      let mut other := dst
      while common != other do
        if other == exit || (common != exit && layout.position common < layout.position other)
        then common := parent[common]! else other := parent[other]!
    parent := parent.set! pc common
  return parent

end Vive.ControlFlow
