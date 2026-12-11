-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Difference.Certificate
import Vive.Core.Optimize.IndexedAccess
import Vive.Core.SSA.Dependencies

/-! Project the SSA dependencies of demanded gaps, solve each slice
    and retain its certified answers for later queries. -/
namespace Vive.Core.GapPlan
open Vive.Analysis.Difference

def access (pc : Nat) (ins : Instr) : Option Demand := do
  let a ← Optimizer.Access.atInstr ins
  guard (a.kind != .host)
  return .indexed pc a.owner a.index a.width

private structure Projection extends Slice where
  complete : Bool

private def Demand.needsSlice (u : Demand) (deps : SSA.Dependencies) : Bool :=
  match u.high, u.low with
  | .extent i, .extent j => deps.observes i || deps.observes j
  | .extent i, _ => deps.observes i
  | _, _ => true

/-- Trace queried indices, extents, guards and join arguments through the
    checked SSA body. The certificate is stated over its frame allocation. -/
private def slice (p : CheckedProc) (dependencies : SSA.Dependencies) (uses : Array Demand) : Option Projection := Id.run do
  unless uses.any (·.needsSlice dependencies) do return none
  let mut extents : Std.HashSet Nat := {}
  let mut words : Std.HashSet Nat := {}
  let mut roots := []
  for u in uses do
    for v in [u.low,u.high] do
      match v with
      | .word i =>
        words := words.insert i
        if let some root := SSA.dependencyAt p.graph u.pc i then roots := root :: roots
      | .extent i => extents := extents.insert i
      | _ => pure ()
  let (tracked,complete) := dependencies.slice extents roots words (Analysis.factLimit - extents.size)
  return some ⟨⟨tracked,extents,p.graph.values⟩,complete⟩

private def States.ofArray (table : Array (Option Facts)) : States := Id.run do
  let mut changes := #[]
  let mut previous := none
  for h : pc in [:table.size] do
    let value := table[pc]
    unless value == previous do
      changes := changes.push (pc,value)
      previous := value
  return ⟨table.size,changes⟩

private structure DemandSlice where
  basis : Slice
  widths : List Nat

private def solve (p : CheckedProc) (batch : DemandSlice) : Plan p := Id.run do
  let {basis,widths} := batch
  let graph := basis.project p
  let edges := graph.foldl (fun n row => n+row.length) 0
  let transfer := propagate graph
  let merge := fun pc dst => if dst ≤ pc then widen widths else meet
  let (visits,solution) := Analysis.iterateInSourceOrder p.code.size {} merge transfer
  let some table := solution | return {projectedEdges := edges, visits}
  let states := States.ofArray table
  if closed : Analysis.closedBy Facts.coveredBy {} transfer states.expand then
    return {certificates := [⟨basis,states,closed⟩],projectedEdges := edges,visits}
  return {projectedEdges := edges, visits}

/-- Keep every width and use of an endpoint pair together. -/
private def splitDemands (uses : Array Demand) : Option (Array Demand × Array Demand) := Id.run do
  let key := fun (u : Demand) => (u.high,u.low)
  let mut keys := #[]
  let mut seen : Std.HashSet (Value × Value) := {}
  for u in uses do
    unless seen.contains (key u) do
      seen := seen.insert (key u)
      keys := keys.push (key u)
  if keys.size < 2 then return none
  let left := (keys.extract 0 (keys.size / 2)).foldl (·.insert ·) ({} : Std.HashSet (Value × Value))
  return some (uses.partition (fun u => left.contains (key u)))

private def Answers.remember (s : Answers p) (c : Certificate p) (u : Demand) : Answers p :=
  match bound : c.width? u.pc u.high u.low with
  | none => s
  | some k =>
    if (s.facts[(u.pc,u.high,u.low)]?).any (k ≤ ·) then s else
    ⟨s.facts.insert (u.pc,u.high,u.low) k, by
      intro pc high low width found
      rw [Std.HashMap.getElem?_insert] at found
      split at found
      · rename_i same
        have eq := beq_iff_eq.mp same
        simp only [Prod.mk.injEq] at eq
        obtain ⟨rfl,rfl,rfl⟩ := eq
        cases found
        exact ⟨c,bound⟩
      · exact s.certified _ _ _ _ found⟩

private def demandSlices (p : CheckedProc) (dependencies : SSA.Dependencies) (uses : Array Demand) :
    Array DemandSlice := Id.run do
  if uses.isEmpty then return #[]
  let mut pending := [uses]
  let mut slices := #[]
  let mut seen : Std.HashSet (Array Nat × Array Nat × List Nat) := {}
  while true do
    let batch :: rest := pending | break
    pending := rest
    let some basis := slice p dependencies batch | continue
    unless basis.complete do
      if let some (a,b) := splitDemands batch then
        pending := a :: b :: pending
        continue
    let widths := batch.foldl (fun ws u => ws.insert u.width) ([] : List Nat)
    let part : DemandSlice := ⟨basis.toSlice,widths⟩
    if slices.isEmpty && pending.isEmpty then return #[part]
    -- All slices share the procedure's SSA names. Only tracked homes,
    -- extents and width thresholds on backedges affect the solve.
    let ordered := fun (xs : Std.HashSet Nat) => xs.toArray.qsort (· < ·)
    let key := (ordered basis.words,ordered basis.extents,widths)
    let (duplicate,next) := seen.containsThenInsert key
    seen := next
    unless duplicate do slices := slices.push part
  return slices

private def replaySlices (p : CheckedProc) (slices : Array DemandSlice) (hi lo : Value) :=
  slices.toList.reverse.flatMap fun batch =>
    if batch.basis.tracks hi && batch.basis.tracks lo then (solve p batch).certificates else []

private def replay (p : CheckedProc) (slices : Thunk (Array DemandSlice)) (noExtentBound : Std.HashSet Nat) : Replay p where
  noExtentBound
  certificates hi lo := replaySlices p slices.get hi lo
  query uses answers := Id.run do
    let mut result := answers
    for batch in slices.get do
      let relevant := uses.filter (fun u => batch.basis.tracks u.high && batch.basis.tracks u.low)
      if !relevant.isEmpty then
        for c in (solve p batch).certificates do
          result := relevant.foldl (fun a u => a.remember c u) result
    return result

/-- A positive width must occur explicitly in a compressed incoming row.
    Stop searching once every requested extent has such a witness. -/
private def Certificate.observeExtents (c : Certificate p) (unseen : Std.HashSet Nat) : Std.HashSet Nat := Id.run do
  let mut remaining := unseen
  for (_,state) in c.states.changes do
    if remaining.isEmpty then break
    let some row := state | continue
    for g in row.gaps do
      if let .extent i := g.high then
        if g.width > 0 then remaining := remaining.erase i
  return remaining

/-- Assign a common length to measured homes and the largest possible
    literal lower bound to scalar arguments. -/
def Model.withLength (p : CheckedProc) (size : Nat) : Model :=
  let lengths := p.code.foldl (init := ({} : Std.HashSet Nat)) fun seen ins =>
    if let .step (.len n _) .. := ins then seen.insert n else seen
  let args := p.decl.args.length
  ⟨(fun i => if i < args then UInt64.size else if lengths.contains i then size else 0),fun _ => size⟩

/-- Try an empty view while allowing a zero counter to enter a loop. -/
private def Model.empty (p : CheckedProc) : Model :=
  let limits := p.code.foldl (init := ({} : Std.HashSet Nat)) fun seen ins =>
    if let .step (.cmp .lt (.reg _) (.reg i)) .. := ins then seen.insert i else seen
  let args := p.decl.args.length
  ⟨(fun i => if i < args then UInt64.size else if limits.contains i then 1 else 0),fun _ => 0⟩

/-- For a fixed set of query sites, remember the strongest answer from
    every slice tracking each pair. A missing or narrower answer then
    needs no replay. The dense certificate is discarded after each slice. -/
private def relational (p : CheckedProc) (dependencies : SSA.Dependencies) (uses : Array Demand)
    (closedDemands : Bool) : Plan p := Id.run do
  let slices := demandSlices p dependencies uses
  if slices.isEmpty then return {}
  if h : slices.size = 1 then return solve p slices[0]
  let mut unobserved : Std.HashSet Nat := {}
  unless closedDemands do
    -- A one-element view passes a nonempty check yet cannot fit a
    -- wider field. Unobserved views can be empty. Keep every slice
    -- for narrower questions and for detailed diagnostics.
    let small := { Model.withLength p 1 with extent := fun i => if dependencies.observes i then 1 else 0 }
    if Model.rulesOut p [small,Model.empty p] uses then
      let extra := replay p (Thunk.pure slices) {}
      return {replayCount := slices.size, additional := some (extra.record uses Demand.width)}
    for u in uses do
      if let .extent i := u.high then unobserved := unobserved.insert i
  let mut answers : Answers p := {}
  let mut edges := 0
  let mut visits := 0
  for batch in slices do
    let part := solve p batch
    edges := edges+part.projectedEdges
    visits := visits+part.visits
    for c in part.certificates do
      unobserved := c.observeExtents unobserved
      answers := uses.foldl (fun a u => a.remember c u) answers
  return {
    answers
    replayCount := slices.size
    projectedEdges := edges
    visits := visits
    additional := if closedDemands then none else some ((replay p (Thunk.pure slices) unobserved).record uses)}

/-- Propagate on the single forward incoming edge of a block, retaining facts
    about values its consumer needs. Joins start from the empty conjunction.
    Validate all incoming edges, including backedges, with the same semantics
    as the full relational solver. -/
private def localFacts (p : CheckedProc) (uses : Array Demand) : Plan p := Id.run do
  let mut words : Std.HashSet Nat := {}
  let mut extents : Std.HashSet Nat := {}
  for u in uses do
    for v in [u.high,u.low] do
      match v with
      | .word i => words := words.insert i
      | .extent i => extents := extents.insert i
      | _ => pure ()
  for i in p.code do
    if let .step (.len n buf) .. := i then
      if extents.contains buf then words := words.insert n
  let basis : Slice := ⟨words,extents,p.graph.values⟩
  let graph := basis.project p
  let mut count := Array.replicate graph.size 0
  for row in graph do
    for (dst,_) in row do count := count.modify dst (·+1)
  let mut keep : Array (List Value) := Array.replicate graph.size []
  let home : Value → Value
    | .version i _ | .result i => .word i
    | v => v
  for (row,pc) in graph.toList.zipIdx do
    for (_,edge) in row do
      keep := keep.modify pc fun vs => edge.effect.action.operands.foldl (fun xs v => xs.insert (home v)) vs
  for u in uses do keep := keep.modify u.pc fun vs => vs.insert u.high |>.insert u.low
  let mut states : Array (Option Facts) := Array.replicate graph.size (some {})
  for h : pc in [:graph.size] do
    for (dst,edge) in graph[pc] do
      unless pc < dst && count[dst]?.getD 0 == 1 do continue
      let relevant := keep[dst]!
      unless relevant.isEmpty do
        let out := edge.apply (states[pc]!.getD {})
        let kept := out.gaps.filter fun g => relevant.contains (home g.low) || relevant.contains (home g.high)
        states := states.set! dst (some {gaps := kept})
  let compact := States.ofArray states
  let edges := graph.foldl (fun n row => n+row.length) 0
  if closed : Analysis.closedBy Facts.coveredBy {} (propagate graph) compact.expand then
    return {certificates := [⟨basis,compact,closed⟩],projectedEdges := edges, visits := graph.size}
  return {}

/-- Small batches already fit the endpoint budget. Dependencies added
    later can still cause a split. -/
private def endpointsFit (uses : Array Demand) : Bool := Id.run do
  if 2 * uses.size ≤ Analysis.factLimit then return true
  let mut endpoints : Std.HashSet Value := {}
  for u in uses do
    endpoints := endpoints.insert u.high |>.insert u.low
    if endpoints.size > Analysis.factLimit then return false
  return true

private def analyzeDemands (p : CheckedProc) (uses : Array Demand) (closedDemands : Bool) : Plan p := Id.run do
  if uses.isEmpty then return {}
  let dependencies := SSA.Dependencies.build p.graph
  if endpointsFit uses then return relational p dependencies uses closedDemands
  let direct := localFacts p uses
  if direct.certificates.isEmpty then return relational p dependencies uses closedDemands
  let missing := uses.filter fun u => !direct.proves u
  if missing.size == uses.size then return relational p dependencies uses closedDemands
  let unobserved := missing.foldl (fun (set : Std.HashSet Nat) u => match u.high with
    | .extent i => if !dependencies.observes i then set.insert i else set
    | _ => set) {}
  let remaining := missing.filter fun u => match u.high with
    | .extent i => !unobserved.contains i | _ => true
  let rest := relational p dependencies remaining (closedDemands := true)
  let original := Thunk.mk fun _ => demandSlices p dependencies uses
  return {
    certificates := direct.certificates ++ rest.certificates
    projectedEdges := direct.projectedEdges + rest.projectedEdges
    visits := direct.visits + rest.visits
    additional := some (replay p original unobserved)
    answers := rest.answers
    replayCount := rest.replayCount}

def analyze (p : CheckedProc) (uses : Array Demand) : Plan p := analyzeDemands p uses false

/-- The caller knows every (pc, high, low) it will query. Widths can still
    vary, so keep the largest certified gap even when it comes from an
    overlapping slice. Queries outside these sites may lose precision. -/
def forSites (p : CheckedProc) (uses : Array Demand) : Plan p := analyzeDemands p uses true

def planAccesses (p : CheckedProc) (resolved : Nat → Bool := fun _ => false) : Plan p := Id.run do
  let mut uses := #[]
  for pc in [:p.code.size] do
    if let some u := access pc p.code[pc]! then
      unless resolved pc do uses := uses.push u
  return (analyze p uses).atSites uses

end Vive.Core.GapPlan
