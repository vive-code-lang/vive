import Vive.Core.Difference.Plan
import Vive.Core.StoredWordPlan
import Lean.Data.Json

namespace Vive.Compiler.Opt
open Core Lean Analysis.Difference

def endpoint (p : CheckedProc) : Value → String
  | .zero => "0"
  | .word i => (p.decl.slots[i]?).elim (toString i) (·.name)
  | .extent i => "extent(" ++ (p.decl.slots[i]?).elim (toString i) (·.name) ++ ")"

private def relation (p : CheckedProc) (e : Gap) :=
  s!"{endpoint p e.low} + {e.width} <= {endpoint p e.high}"

/-- Walk the certified incoming states. Report where a transfer establishes
    or loses the selected relation, and where a join weakens it. -/
def evidence (p : CheckedProc) (plan : GapPlan.Plan p) (q : GapPlan.Demand) : List Json × List Json := Id.run do
  let mut result := #[]
  let mut groups := #[]
  for cert in plan.certificates do
    unless cert.basis.tracks q.high && cert.basis.tracks q.low do continue
    let graph := cert.basis.project p
    let mut incoming := Array.replicate graph.size []
    for h : src in [:graph.size] do
      for (dst,t) in graph[src] do incoming := incoming.modify dst ((src,t) :: ·)
    let atUse := cert.table[q.pc]?.join.getD {}
    let incomingBounds := incoming[q.pc]!.filterMap fun (src,t) => do
      let before ← cert.table[src]?.join
      return Json.mkObj [("from",toJson src),("gap",toJson ((t.apply before).bound q.low q.high))]
    groups := groups.push (Json.mkObj [("words",toJson cert.basis.words.size),
      ("extents",toJson cert.basis.extents.size),("gap",toJson (atUse.bound q.low q.high)),
      ("incoming",toJson incomingBounds)])
    let intermediate := atUse.gaps.filter fun e => e.high == q.high
    let supporting := intermediate ++ atUse.gaps.filter fun e =>
      e.low == q.low && intermediate.any (fun next => next.low == e.high)
    for goal in (⟨q.low,q.high,q.width⟩ :: supporting).eraseDups do
      let fit := fun (f : Facts) => (f.bound goal.low goal.high).any (goal.width ≤ ·)
      let mut pending := [q.pc]
      let mut visited : Std.HashSet Nat := {}
      while !pending.isEmpty do
        let pc :: rest := pending | break
        pending := rest
        if visited.contains pc then continue
        visited := visited.insert pc
        let joined := cert.table[pc]?.join
        for (src,t) in incoming[pc]! do
          let some before := cert.table[src]?.join | continue
          let after := t.apply before
          let edge := match p.code[src]! with
            | .step _ yes no => if yes == no then "shared" else if yes == pc then "success" else "refusal"
            | _ => "jump"
          let change := if fit before != fit after then
              some (if fit after then "established" else "invalidated")
            else if fit after && !(joined.any fit) then some "weakened at join"
            else none
          if let some kind := change then
            let line := p.decl.body[src]!
            result := result.push (Json.mkObj [("pc",toJson src),("next",toJson pc),("edge",toJson edge),
              ("effect",toJson kind),("relation",toJson (relation p goal)),("location",toJson line.location),
              ("source",toJson (String.intercalate " " line.words))])
          else pending := src :: pending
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
