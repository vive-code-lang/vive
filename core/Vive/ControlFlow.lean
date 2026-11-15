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

private structure DominatorLinks where
  ancestor : Array Nat
  label : Array Nat

/-- Return the label with minimum semidominator on the linked path, and
    compress that path. Vertex numbers here are DFS preorder indices. -/
private def DominatorLinks.evaluate (links : DominatorLinks) (semi : Array Nat) (v : Nat) :
    Nat × DominatorLinks := Id.run do
  let none := semi.size
  if links.ancestor[v]! == none then return (v,links)
  let mut links := links
  let mut path := []
  let mut x := v
  while links.ancestor[links.ancestor[x]!]! != none do
    path := x :: path
    x := links.ancestor[x]!
  for i in path do
    let parent := links.ancestor[i]!
    let other := links.label[parent]!
    let better := if semi[other]! < semi[links.label[i]!]! then other else links.label[i]!
    links := { label := links.label.set! i better,
               ancestor := links.ancestor.set! i links.ancestor[parent]! }
  return (links.label[v]!,links)

/-- Lengauer–Tarjan with simple linking. Unreachable vertices have the sentinel
    edges.size. A root is its own immediate dominator. -/
def immediateDominators (edges predecessors : Array (List Nat)) (root : Nat) : Array Nat := Id.run do
  let n := edges.size
  let mut number := Array.replicate n n
  let mut vertex := #[]
  let mut parent := #[]
  let mut stack := [(root,0)]
  while true do
    let (v,p) :: rest := stack | break
    stack := rest
    if number[v]! == n then
      let i := vertex.size
      number := number.set! v i
      vertex := vertex.push v
      parent := parent.push p
      stack := edges[v]!.foldr (fun child work => (child,i) :: work) stack
  let size := vertex.size
  let mut semi := Array.range size
  let mut links : DominatorLinks := ⟨Array.replicate size size,Array.range size⟩
  let mut bucket := Array.replicate size ([] : List Nat)
  let mut idom := Array.replicate size 0
  for offset in [1:size] do
    let w := size-offset
    let mut best := w
    for pred in predecessors[vertex[w]!]! do
      let v := number[pred]!
      if v == n then continue
      let (u,next) := links.evaluate semi v
      links := next
      best := min best semi[u]!
    semi := semi.set! w best
    bucket := bucket.modify best (w :: ·)
    let ancestor := parent[w]!
    links := {links with ancestor := links.ancestor.set! w ancestor}
    for v in bucket[ancestor]! do
      let (u,next) := links.evaluate semi v
      links := next
      idom := idom.set! v (if semi[u]! < semi[v]! then u else ancestor)
    bucket := bucket.set! ancestor []
  let mut result := (Array.replicate n n).set! root root
  for i in [1:size] do
    if idom[i]! != semi[i]! then idom := idom.set! i idom[idom[i]!]!
    result := result.set! vertex[i]! vertex[idom[i]!]!
  return result

/-- Immediate postdominators in the acyclic reachable projection. A synthetic
    exit joins every terminal block and keeps original procedure numbering. -/
def acyclicJoins? (edges : Array (List Nat)) : Option (Array Nat) := do
  let layout ← reversePostorder? edges
  let exit := edges.size
  let mut back := Array.replicate (exit+1) []
  let mut forward := edges.push []
  for pc in layout.order do
    let targets := edges[pc]!
    guard (targets.all fun dst => layout.position pc < layout.position dst)
    if targets.isEmpty then
      back := back.modify exit (pc :: ·)
      forward := forward.set! pc [exit]
    else
      for dst in targets do back := back.modify dst (pc :: ·)
  let parents := immediateDominators back forward exit
  return (parents.extract 0 exit).map (min exit)
end Vive.ControlFlow
