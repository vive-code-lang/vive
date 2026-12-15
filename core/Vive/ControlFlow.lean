-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ControlFlow.Reachable
import Vive.ControlFlow.Layout

namespace Vive.ControlFlow

/-- End each source-order loop after its last reachable backedge. -/
def loopEnds (edges : Array (List Nat)) (live : Array Bool) : Array Nat := Id.run do
  let mut stops := Array.replicate edges.size 0
  for h : src in [:edges.size] do
    if live[src]! then
      for dst in edges[src] do
        if dst ≤ src then stops := stops.set! dst (max stops[dst]! (src+1))
  return stops

private structure DominatorLinks where
  ancestor : Array Nat
  label : Array Nat

/-- Return the label with minimum semidominator on the linked path, and
    compress that path. Vertex numbers here are DFS preorder indices. -/
private def DominatorLinks.evaluate (links : DominatorLinks) (semi : Array Nat) (firstLinked v : Nat) :
    Nat × DominatorLinks := Id.run do
  let mut links := links
  let mut path := []
  let mut x := v
  while links.ancestor[x]! ≥ firstLinked do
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
  -- The DFS parent is a predecessor. If it wins the semidominator
  -- search, it is also the immediate dominator and needs no bucket.
  let mut semi := parent
  let mut links : DominatorLinks := ⟨parent,Array.range size⟩
  let mut bucket := Array.replicate size ([] : List Nat)
  let mut idom := parent
  for offset in [1:size] do
    let w := size-offset
    -- Links are active on a suffix of DFS preorder. It starts above w
    -- during the predecessor search and at w when resolving the bucket.
    let ancestor := parent[w]!
    let mut best := ancestor
    for pred in predecessors[vertex[w]!]! do
      let v := number[pred]!
      if v ≤ w then best := min best v
      else if v != n then
        let (u,next) := links.evaluate semi (w+1) v
        links := next
        best := min best semi[u]!
    if best != ancestor then
      semi := semi.set! w best
      bucket := bucket.modify best (w :: ·)
    for v in bucket[ancestor]! do
      let (u,next) := links.evaluate semi w v
      links := next
      idom := idom.set! v (if semi[u]! < semi[v]! then u else ancestor)
    bucket := bucket.set! ancestor []
  let mut result := number.set! root root
  for i in [1:size] do
    if idom[i]! != semi[i]! then idom := idom.set! i idom[idom[i]!]!
    result := result.set! vertex[i]! vertex[idom[i]!]!
  return result

end Vive.ControlFlow
