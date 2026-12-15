-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Continuation
import Vive.ControlFlow.Loops

namespace Vive.Core.Loops

structure Region where
  header : Nat
  /-- Half-open interval in the procedure's canonical instruction ranks. -/
  first : Nat
  stop : Nat
  private body : Thunk (Array Nat) := Thunk.mk fun _ => #[]
  private positions : Array Nat
  /-- Original instruction PCs of backedges into the header. -/
  latches : Array Nat
  entries : Array Continuation
  backedges : Array Continuation
  exits : Array Continuation
  /-- The enclosing and immediately nested headers are original PCs. -/
  parent : Option Nat
  children : Array Nat

instance : Inhabited Region := ⟨⟨0,0,0,Thunk.pure #[],#[],#[],#[],#[],#[],none,#[]⟩⟩

/-- Sorted original instruction PCs, including nested regions. Materialized
    only when an analysis requests the complete body. -/
@[inline] def Region.members (region : Region) : Array Nat := region.body.get

@[inline] def Region.size (region : Region) := region.stop-region.first

@[inline] def Region.contains (region : Region) (pc : Nat) : Bool :=
  (region.positions[pc]?).any (fun rank => region.first ≤ rank && rank < region.stop)

/-- Dense index of a member PC within this region's rank interval. -/
@[inline] def Region.index (region : Region) (pc : Nat) : Nat :=
  region.positions[pc]! - region.first

instance : Repr Region where
  reprPrec r n := reprPrec (r.header,r.members,r.latches,r.entries,r.backedges,r.exits,r.parent,r.children) n

structure Info (p : CheckedProc) where
  /-- Inner loops precede their parents. -/
  regions : Array Region := #[]
  /-- Cyclic components remaining after removing dominance backedges. -/
  irreducible : Array (Array Nat) := #[]
  private innermost : Array Nat := #[]
  private positions : Array Nat := #[]
  deriving Inhabited

instance : Repr (Info p) where
  reprPrec info n := reprPrec (info.regions,info.irreducible) n

/-- Map each original PC to its canonical position for plan selection. Acyclic
    procedures allocate the identity layout only when selection needs it. -/
def Info.ranks (info : Info p) : Array Nat :=
  if info.positions.isEmpty then Array.range p.code.size else info.positions

/-- Index of each site's innermost natural loop, or the region count outside loops. -/
@[inline] def Info.directOwners (info : Info p) := info.innermost

/-- Return the innermost natural loop at an original instruction. -/
@[inline] def Info.owner? (info : Info p) (pc : Nat) : Option Region :=
  info.innermost[pc]?.bind (info.regions[·]?)

/-- A natural loop owns its own header. Look it up without walking
    unrelated loops or materializing any member lists. -/
def Info.atHeader? (info : Info p) (pc : Nat) : Option Region := do
  let region ← info.owner? pc
  guard (region.header == pc)
  return region

/-- Coverage of a site-local candidate in a natural loop, a residual cyclic
    component or a single acyclic instruction. -/
def Info.membersAt (info : Info p) (pc : Nat) : Array Nat :=
  match info.owner? pc with
  | some r => r.members
  | none => (info.irreducible.find? (·.binSearchContains pc (· < ·))).getD #[pc]

/-- Candidate sites in reachable cyclic control flow, in original PC order.
    Each PC occurs once even when it belongs to several nested loops. -/
def Info.cyclicPCs (info : Info p) : Array Nat := Id.run do
  let outside := info.regions.size
  if outside == 0 && info.irreducible.size == 0 then return #[]
  let mut ids := info.directOwners
  if ids.isEmpty then ids := Array.replicate p.code.size outside
  -- Residual sites can overlap natural loops. Mark them in this local copy.
  for component in info.irreducible do
    for pc in component do ids := ids.set! pc (outside + 1)
  let mut pcs := #[]
  for h : pc in [:ids.size] do
    if ids[pc] != outside then pcs := pcs.push pc
  return pcs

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
    outgoing := outgoing.push row
  let forest := ControlFlow.LoopForest.discover edges
  if forest.loops.isEmpty then return { irreducible := forest.irreducible.map pcs }
  let outside := forest.loops.size
  let mut indices := Array.replicate (heads.size + 1) outside
  for i in [:outside] do indices := indices.set! forest.loops[i]!.header i
  let mut boundaries := #[0]
  let mut ranks := Array.replicate p.code.size 0
  let innermost := blockOf.map fun b => indices[forest.owner[b]!]!
  let mut next := 0
  for b in forest.order do
    for pc in [heads[b]!:stop b] do
      ranks := ranks.set! pc next
      next := next + 1
    boundaries := boundaries.push next
  let mut regions : Array Region := forest.loops.map fun loop => {
    header := heads[loop.header]!, first := boundaries[loop.first]!, stop := boundaries[loop.stop]!,
    body := Thunk.mk fun _ => pcs loop.blocks, positions := ranks,
    parent := loop.parent.map (heads[·]!), children := loop.children.map (heads[·]!),
    entries := if loop.header == 0 then #[Continuation.ofEdge p .entry 0] else #[],
    backedges := #[], exits := #[], latches := #[] }
  -- Charge an edge to precisely the regions it exits, stopping at the first
  -- common ancestor. Dead predecessors supply no SSA arguments.
  for b in forest.reachable do
    let pc := stop b - 1
    let owner := innermost[pc]!
    for (targetPC,kind) in outgoing[b]! do
      let index := indices[blockOf[targetPC]!]!
      if index == outside && owner == innermost[targetPC]! then continue
      let e := Continuation.ofEdge p (.from pc kind) targetPC
      if index != outside then
        regions := regions.modify index fun r =>
          if r.contains pc then
            {r with backedges := r.backedges.push e,
                    latches := if r.latches.back? == some pc then r.latches else r.latches.push pc}
          else {r with entries := r.entries.push e}
      let mut i := owner
      while i != outside do
        if regions[i]!.contains targetPC then break
        let parent := regions[i]!.parent
        regions := regions.modify i fun r => {r with exits := r.exits.push e}
        i := parent.elim outside (innermost[·]!)
  regions := regions.map fun r => {r with latches := r.latches.qsort (· < ·)}
  return ⟨regions, forest.irreducible.map pcs, innermost, ranks⟩

end Vive.Core.Loops
