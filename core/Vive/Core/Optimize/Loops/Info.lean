-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Continuation
import Vive.ControlFlow.Loops

namespace Vive.Core.Loops

structure Region where
  header : Nat
  /-- Sorted original instruction PCs, including nested regions. -/
  members : Array Nat
  /-- Original instruction PCs of backedges into the header. -/
  latches : Array Nat
  entries : Array Continuation
  backedges : Array Continuation
  exits : Array Continuation
  /-- The enclosing and immediately nested headers are original PCs. -/
  parent : Option Nat
  children : Array Nat
  deriving Repr, Inhabited

@[inline] def Region.contains (region : Region) (pc : Nat) : Bool :=
  region.members.binSearchContains pc (· < ·)

structure Info (p : CheckedProc) where
  /-- Inner loops precede their parents. -/
  regions : Array Region := #[]
  /-- Cyclic components remaining after removing dominance backedges. -/
  irreducible : Array (Array Nat) := #[]
  deriving Repr, Inhabited

private def mayCycle (code : Array Instr) : Bool := Id.run do
  for h : pc in [:code.size] do
    match code[pc] with
    | .jump dst => if dst ≤ pc then return true
    | .step op yes no => if yes ≤ pc || (no ≤ pc && op.canTakeFailure) then return true
    | _ => pure ()
  return false

def discover (p : CheckedProc) : Info p := Id.run do
  unless mayCycle p.code do return {}
  let mut heads := #[]
  let mut blockOf := #[]
  for h : pc in [:p.graph.heads.size] do
    if p.graph.heads[pc] == pc then heads := heads.push pc
    blockOf := blockOf.push (heads.size - 1)
  let stop := fun b => (heads[b + 1]?).getD p.code.size
  let pcs := fun (blocks : Array Nat) => Id.run do
    let mut result := #[]
    for b in blocks do
      for pc in [heads[b]!:stop b] do result := result.push pc
    return result
  let mut edges := #[]
  let mut outgoing := #[]
  for b in [:heads.size] do
    let pc := stop b - 1
    let row := SSA.successors p.code[pc]!
    edges := edges.push ((row.map fun (dst, _) => blockOf[dst]!).eraseDups)
    outgoing := outgoing.push (row.toArray.map fun (dst, kind) =>
      Continuation.ofEdge p (.from pc kind) dst)
  let forest := ControlFlow.LoopForest.discover edges
  if forest.loops.isEmpty then return { irreducible := forest.irreducible.map pcs }
  let mut incoming := Array.replicate heads.size (#[] : Array Continuation)
  incoming := incoming.modify 0 (·.push (Continuation.ofEdge p .entry 0))
  -- A dead predecessor contributes neither an entry nor an SSA argument.
  for b in forest.reachable do
    for e in outgoing[b]! do incoming := incoming.modify blockOf[e.target]! (·.push e)
  let mut marked := Array.replicate heads.size heads.size
  let mut regions := #[]
  for loop in forest.loops do
    let header := loop.header
    for b in loop.blocks do marked := marked.set! b header
    let inside := fun pc => marked[blockOf[pc]!]! == header
    let mut entries := #[]
    let mut backedges := #[]
    let mut latches := #[]
    for e in incoming[header]! do
      if let .from src _ := e.edge then
        if inside src then
          backedges := backedges.push e
          if latches.back? != some src then latches := latches.push src
          continue
      entries := entries.push e
    let mut exits := #[]
    for b in loop.blocks do
      for e in outgoing[b]! do
        unless inside e.target do exits := exits.push e
    regions := regions.push {
      header := heads[header]!, members := pcs loop.blocks, latches := latches.qsort (· < ·),
      entries, backedges, exits,
      parent := loop.parent.map (heads[·]!), children := loop.children.map (heads[·]!) }
  return ⟨regions, forest.irreducible.map pcs⟩

end Vive.Core.Loops
