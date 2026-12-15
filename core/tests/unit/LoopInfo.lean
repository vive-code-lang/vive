import Vive.ControlFlow.Joins
import Vive.Core.SSA.Build
import Vive.Core.Optimize.Loops.Info
import Vive.Core.Optimize.Loops.Work

open Vive.Core Vive.Core.Loops

private def choose (yes no : Nat) : Instr := .step (.cmp .eq (.lit 1) (.lit 2)) yes no

-- Both arms of the inner comparison have their own latch. The block following
-- the inner exit still belongs to the outer loop under either physical layout.
private def nested (order : Array Nat) : Bool := Id.run do
  let code : Array Instr := #[.jump 1, choose 2 8, choose 3 6, choose 4 5,
    .jump 2, .jump 2, .jump 7, .jump 1, .ret true]
  let mut rank := Array.replicate code.size 0
  for i in [:order.size] do rank := rank.set! order[i]! i
  let pos := fun (pc : Nat) => rank[pc]!
  let p := CheckedProc.ofCode default (order.map fun pc => code[pc]!.retarget pos)
  let info := discover p
  let #[inner, outer] := info.regions | return false
  let member := fun (pcs : Array Nat) => (pcs.map pos).qsort (· < ·)
  let exits := fun (r : Region) => r.exits.map fun e => (e.edge, e.target)
  let intervals := info.regions.all fun r => (Array.range code.size).all fun pc =>
    let atPC := info.ranks[pc]!
    (r.first ≤ atPC && atPC < r.stop) == r.members.contains pc
  let work := Work.regions p info.directOwners (info.regions.map (·.parent))
  return work.map (·.branches) == #[2,3] &&
    inner.header == pos 2 && inner.members == member #[2,3,4,5] &&
    inner.latches == member #[4,5] && inner.parent == some (pos 1) &&
    outer.children == #[pos 2] && outer.members == member #[1,2,3,4,5,6,7] &&
    intervals && info.membersAt (pos 3) == inner.members &&
    info.membersAt (pos 6) == outer.members && info.membersAt (pos 8) == #[pos 8] &&
    exits inner == #[(.from (pos 2) .refusal, pos 6)] &&
    exits outer == #[(.from (pos 1) .refusal, pos 8)] && info.irreducible.isEmpty

#guard nested (Array.range 9)
#guard nested #[0,6,8,4,1,7,3,2,5]
-- The first block of both loops is in the inner body, before either header.
#guard nested #[0,4,6,8,1,7,3,2,5]

-- Block 0 is unreachable. Neither entry into the 4↔5 cycle dominates it.
#guard Vive.ControlFlow.immediateDominators
  #[[3],[2,6],[3,5],[4],[5],[4],[3]]
  #[[],[],[1],[0,2,6],[3,5],[2,4],[1]] 1 == #[7,1,1,1,1,1,1]

-- The 1↔2 cycle has two entries. Loop 2 inside it has a self-loop child 3.
private def irreducible := discover <| CheckedProc.ofCode default
  #[choose 1 2, choose 2 4, choose 1 3, choose 2 3, .ret true]
#guard irreducible.irreducible == #[#[1,2]]
#guard irreducible.regions.map (·.header) == #[3,2]
#guard irreducible.regions[0]!.parent == some 2
#guard irreducible.cyclicPCs == #[1,2,3]
#guard (discover (CheckedProc.ofCode default #[choose 1 2, .jump 2, .jump 1])).cyclicPCs == #[1,2]

-- A backward jump in an acyclic layout and a dead self-loop need no planner.
private def dag := discover <| CheckedProc.ofCode default
  #[.jump 3, .ret true, .jump 2, .jump 1]
#guard dag.regions.isEmpty && dag.irreducible.isEmpty

private def joins? (edges : Array (List Nat)) (root budget : Nat) := do
  let join ← Vive.ControlFlow.acyclicJoins? edges.size root budget (edges[·]!)
  return (Array.range edges.size).map join

-- The two paths meet at 7. Their shared tail counts once against the
-- budget, and the unreachable cycle at 9 contributes nothing.
private def diamond := #[[4,5],[6],[3],[7],[1],[2],[7],[8],[],[9]]
#guard joins? diamond 0 9 == some #[7,6,3,7,1,2,7,8,10,10]
#guard (joins? diamond 0 8).isNone
#guard joins? #[[0],[2,3],[],[4],[]] 1 4 == some #[5,5,5,4,5]
#guard (joins? #[[1],[2,0],[]] 0 3).isNone

private def refusedCall : Bool := Id.run do
  let args : List Slot := [{name := "data", ty := .bytes, live := true},
    {name := "cursor", ty := .word, live := true}]
  let names := args.map (·.name)
  let d : Proc := {(default : Proc) with name := "window", args, yes := names, no := names}
  let p := CheckedProc.ofCode d
    #[.jump 1, .step (.call d.name [] [0,1] [⟨0,.lit 0,.lit 4,1⟩]) 2 3, .jump 1, .ret false]
    (calls := SSA.signatures [d])
  let #[r] := (discover p).regions | return false
  let some returned := p.graph.sites[3]!.returns.find? (·.home == 1) | return false
  let incoming := fun (kind : SSA.Exit) => do
    let e ← r.exits.find? fun e => e.edge == .from 1 kind && e.target == 3
    e.arguments.lookup returned.value
  return r.exits.size == 2 && incoming .refusal == some (.result 1 1 false) &&
    incoming .preflight == p.graph.valueAt? 1 1 && incoming .preflight != incoming .refusal

#guard refusedCall
