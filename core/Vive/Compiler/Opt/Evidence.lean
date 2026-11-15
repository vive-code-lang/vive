import Vive.Core.Difference.Plan
import Vive.Core.StoredWordPlan
import Lean.Data.Json

namespace Vive.Compiler.Opt
open Core Lean Analysis.Difference

def endpoint (p : CheckedProc) : Value → String
  | .zero => "0"
  | .word i => (p.decl.slots[i]?).elim (toString i) (·.name)
  | .version i stamp => s!"{(p.decl.slots[i]?).elim (toString i) (·.name)}@{stamp}"
  | .result i => s!"result({i})"
  | .extent i => "extent(" ++ (p.decl.slots[i]?).elim (toString i) (·.name) ++ ")"

private def relation (p : CheckedProc) (e : Gap) :=
  s!"{endpoint p e.low} + {e.width} <= {endpoint p e.high}"

/-- Walk the certified incoming states. Report where a transfer establishes
    or loses the selected relation, and where a join weakens it. -/
def evidence (p : CheckedProc) (plan : GapPlan.Plan p) (q : GapPlan.Demand) : List Json × List Json := Id.run do
  let mut result := #[]
  let mut groups := #[]
  for cert in plan.certificatesFor q.high q.low do
    unless cert.basis.tracks q.high && cert.basis.tracks q.low do continue
    let graph := cert.basis.project p
    let mut incoming := Array.replicate graph.size []
    for h : src in [:graph.size] do
      for (dst,t) in graph[src] do incoming := incoming.modify dst ((src,t) :: ·)
    let low := GapPlan.atNames (cert.basis.atPC q.pc) q.low
    let high := GapPlan.atNames (cert.basis.atPC q.pc) q.high
    let atUse := (cert.states.atPC q.pc).getD {}
    let incomingBounds := incoming[q.pc]!.filterMap fun (src,t) => do
      let before ← (cert.states.atPC src)
      return Json.mkObj [("from",toJson src),("gap",toJson ((t.apply before).bound low high))]
    groups := groups.push (Json.mkObj [("words",toJson cert.basis.words.size),
      ("extents",toJson cert.basis.extents.size),("gap",toJson (atUse.bound low high)),
      ("incoming",toJson incomingBounds)])
    let intermediate := atUse.gaps.filter fun e => e.high == high
    let supporting := intermediate ++ atUse.gaps.filter fun e =>
      e.low == low && intermediate.any (fun next => next.low == e.high)
    for goal in (⟨low,high,q.width⟩ :: supporting).eraseDups do
      let fit := fun (g : Gap) (f : Facts) => (f.bound g.low g.high).any (g.width ≤ ·)
      let mut pending := [(q.pc,goal.low,goal.high)]
      let mut visited : Std.HashSet (Nat × Value × Value) := {}
      while !pending.isEmpty do
        let item@(pc,lo,hi) :: rest := pending | break
        pending := rest
        if visited.contains item then continue
        visited := visited.insert item
        let current := {goal with low := lo, high := hi}
        let joined := (cert.states.atPC pc)
        for (src,t) in incoming[pc]! do
          let some before := (cert.states.atPC src) | continue
          let after := t.apply before
          let previous := {goal with low := t.source lo, high := t.source hi}
          let edge := match p.code[src]! with
            | .step _ yes no => if yes == no then "shared" else if yes == pc then "success" else "refusal"
            | _ => "jump"
          let change := if fit previous before != fit current after then
              some (if fit current after then "established" else "invalidated")
            else if fit current after && !(joined.any (fit current)) then some "weakened at join"
            else none
          if let some kind := change then
            let line := p.decl.body[src]!
            result := result.push (Json.mkObj [("pc",toJson src),("next",toJson pc),("edge",toJson edge),
              ("effect",toJson kind),("relation",toJson (relation p current)),("location",toJson line.location),
              ("source",toJson (String.intercalate " " line.words))])
          else pending := (src,previous.low,previous.high) :: pending
  return (result.toList.eraseDups,groups.toList)

/-- Inspection only. Walk backwards while the selected bound already held;
    report the incoming operations that first established it on each path. -/
def boundOrigins (p : CheckedProc) (cert : StoredWord.Certificate p) (pc slot cap : Nat) : List Json := Id.run do
  let mut predecessors := Array.replicate p.code.size []
  for src in [:p.code.size] do
    if cert.table[src]?.join.isSome then
      for (dst,_) in SSA.successors p.code[src]! do
        predecessors := predecessors.modify dst (src :: ·)
  let mut todo := [(pc,slot)]
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut origins : Std.HashSet Nat := {}
  while !todo.isEmpty do
    let key :: rest := todo | break
    todo := rest
    if seen.contains key then continue
    seen := seen.insert key
    let (dst,home) := key
    for src in predecessors[dst]! do
      let before := cert.table[src]!.get!
      let carry := fun i => StoredWord.argBound before (.reg i) ≤ cap
      match p.code[src]! with
      | .step (.set target (.reg fromSlot)) .. =>
        let prev := if target == home then fromSlot else home
        if carry prev then todo := (src,prev) :: todo else origins := origins.insert src
      | .step op .. =>
        let preserves := [true,false].all fun ok => (Range.writtenSlots ok op).any (!·.contains home)
        if preserves && carry home then todo := (src,home) :: todo else origins := origins.insert src
      | _ => todo := (src,home) :: todo
  return origins.toList.mergeSort.map fun src =>
    let line := p.decl.body[src]?
    Json.mkObj [("pc",toJson src),("location",toJson (line.map (·.location))),
      ("instruction",toJson (line.map fun l => String.intercalate " " l.words))]

end Vive.Compiler.Opt
