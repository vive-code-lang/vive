import Vive.Core.Difference.Certificate
import Vive.Core.Optimize.Elision.Certificate
import Vive.Core.StoredWordPlan
import Vive.Compiler.Opt.Report

namespace Vive.Compiler.Opt
open Core Lean Analysis.Difference

private def endpoint (slot : Nat → String) : Value → String
  | .zero => "0"
  | .word i => slot i
  | .version i stamp => s!"{slot i}@{stamp}"
  | .result i => s!"result({i})"
  | .extent i => "extent(" ++ slot i ++ ")"

def relation (slot : Nat → String) (e : Gap) :=
  s!"{endpoint slot e.low} + {e.width} <= {endpoint slot e.high}"

private def supporting (f : Facts) (low high : Value) : List Gap :=
  let intermediate := f.gaps.filter (·.high == high)
  intermediate ++ f.gaps.filter fun e =>
    e.low == low && intermediate.any (fun next => next.low == e.high)

def facts (slot : Nat → String) (g : GapPlan.Plan p) (q : GapPlan.Demand) :=
  (g.certificatesFor q.high q.low).flatMap fun c =>
    (c.states.atPC q.pc).toList.flatMap fun f =>
      let name := GapPlan.atNames (c.basis.atPC q.pc)
      (supporting f (name q.low) (name q.high)).map (relation slot)

private def transition (p : CheckedProc) (src dst : Nat) (kind claim : String) : Transition :=
  let edge := match p.code[src]! with
    | .step _ yes no => if yes == no then "shared" else if yes == dst then "success" else "refusal"
    | _ => "jump"
  let line := p.decl.body[src]!
  ⟨src,dst,edge,kind,claim,line.location,String.intercalate " " line.words⟩

open Optimizer.Elision in
private def inequality (slot : Nat → String) (g : Form) : String :=
  let side := fun (sign : Int) => Id.run do
    let mut parts := #[]
    for (x,k) in g.terms do
      if k * sign ≤ 0 then continue
      let name := endpoint slot (match x with | .word i => .word i | .size i => .extent i)
      parts := parts.push (if k.natAbs == 1 then name else s!"{k.natAbs} * {name}")
    if g.offset * sign > 0 then parts := parts.push (toString g.offset.natAbs)
    return if parts.isEmpty then "0" else String.intercalate " + " parts.toList
  side (-1) ++ " <= " ++ side 1

open Optimizer.Elision in
/-- Follow the validated premises of the selected access, including those
    on other incoming edges. Skip steps that just carry the same fact. -/
def accessEvidence (p : CheckedProc) (slot : Nat → String) (frames : Frames) (rows : Rows)
    (preds : Array (List Nat)) (pc : Nat) (access : Optimizer.Access) : List Transition := Id.run do
  let mut result := #[]
  let mut seen : Std.HashSet (Nat × Form) := {}
  let mut pending := [(pc,Form.fits access)]
  let count := p.decl.slots.length
  while !pending.isEmpty do
    let (dst,need) :: rest := pending | break
    pending := rest
    if need.obvious then continue
    let some goal := (rows.getD dst []).find? (fun g => Row.entails [g] need) | continue
    if seen.contains (dst,goal) then continue
    seen := seen.insert (dst,goal)
    for src in preds[dst]!.eraseDups do
      let mut reported := false
      for (next,e) in edges count frames p.code[src]! do
        if next != dst then continue
        let some proof := (e.alternatives goal []).find? (·.all (rows.getD src []).entails) | continue
        if !reported && proof != [goal] then
          reported := true
          result := result.push (transition p src dst "established" (inequality slot goal))
        for g in proof do pending := (src,g) :: pending
  return result.toList

/-- Walk the certified incoming states. Report where a transfer establishes
    or loses the selected relation, and where a join weakens it. -/
def evidence (p : CheckedProc) (slot : Nat → String) (plan : GapPlan.Plan p) (q : GapPlan.Demand) :
    List Transition × List CertifiedGroup := Id.run do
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
      return IncomingBound.mk src ((t.apply before).bound low high)
    groups := groups.push (CertifiedGroup.mk cert.basis.words.size cert.basis.extents.size
      (atUse.bound low high) incomingBounds)
    for goal in (⟨low,high,q.width⟩ :: supporting atUse low high).eraseDups do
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
          let change := if fit previous before != fit current after then
              some (if fit current after then "established" else "invalidated")
            else if fit current after && !(joined.any (fit current)) then some "weakened at join"
            else none
          if let some kind := change then
            result := result.push (transition p src pc kind (relation slot current))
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
      let carry := fun i => StoredWord.Frame.upper before (.reg i) ≤ cap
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
