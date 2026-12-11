-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Difference
import Vive.Analysis.Flow.Solver
import Vive.Core.WrittenSlots
import Vive.Core.Optimize.IndexedAccess
import Vive.Core.Difference.Coordinates

namespace Vive.Core.GapPlan
open Vive.Analysis.Difference

structure Demand where
  pc : Nat
  high : Value
  low : Value
  width : Nat
  deriving Inhabited

def Demand.indexed (pc view : Nat) (index : Arg) (width : Nat) : Demand := match index with
  | .reg i => ⟨pc,.extent view,.word i,width⟩
  | .lit i => ⟨pc,.extent view,.zero,i.toNat + width⟩

def access (pc : Nat) (ins : Instr) : Option Demand := do
  let a ← Optimizer.Access.atInstr ins
  guard (a.kind != .host)
  return .indexed pc a.owner a.index a.width

structure Slice where
  words : Std.HashSet Nat
  extents : Std.HashSet Nat
  names : SSA.Values := #[]

private structure Projection extends Slice where
  complete : Bool

/-- Trace queried indices, extents, guards and join arguments through the
    checked SSA body. The certificate is stated over its frame allocation. -/
private def slice (p : CheckedProc) (dependencies : SSA.Dependencies) (uses : Array Demand) : Option Projection := Id.run do
  let mut extents : Std.HashSet Nat := {}
  let mut words : Std.HashSet Nat := {}
  let mut roots := []
  let mut scalarGoal := false
  for u in uses do
    for v in [u.low,u.high] do
      match v with
      | .word i =>
        words := words.insert i
        if let some root := SSA.dependencyAt p.graph u.pc i then roots := root :: roots
      | .extent i => extents := extents.insert i
      | _ => pure ()
    unless u.high matches .extent _ do scalarGoal := true
  unless scalarGoal || dependencies.observes extents do return none
  let (tracked,complete) := dependencies.slice extents roots words (Analysis.factLimit - extents.size)
  return some ⟨⟨tracked,extents,p.graph.values⟩,complete⟩

def Slice.tracks (s : Slice) : Value → Bool
  | .zero => true | .word i => s.words.contains i | .extent i => s.extents.contains i
  | _ => false

private def Slice.tracksOperand (s : Slice) : Value → Bool
  | .result i | .version i _ => s.words.contains i
  | v => s.tracks v

def operation (names : Names) (ok : Bool) : Op → Action
  | .len d v => if d != v then .establish (.result d) (.extent v) 0 else .keep
  | .openWindow ⟨d,_,_,(.lit n),_⟩ => if ok then .establish .zero (.extent d) n.toNat else .keep
  | .openWindow ⟨d,_,_,(.reg n),_⟩ => if ok then .establish (key names n) (.extent d) 0 else .keep
  | .set d (.lit k) => if k == 0 then .establish (.result d) .zero 0 else .keep
  | .set d (.reg src) => .copy (.result d) (key names src)
  | .bin .sub d (.reg src) (.lit k) => .retreat (.result d) (key names src) k.toNat
  | .bin .sub d (.reg hi) (.reg lo) => .subtract (.result d) (key names lo) (key names hi)
  | .bin .add d (.reg src) (.lit k) | .bin .add d (.lit k) (.reg src) =>
    .advance (.result d) (key names src) k.toNat
  | .cmp c (.reg a) (.reg b) => .compare (key names a) (key names b) (c.edge ok)
  | .cmp c (.reg a) (.lit k) => .establish .zero (key names a) ((c.edge ok).lowerBound k.toNat)
  | .cmp c (.lit k) (.reg a) => .establish .zero (key names a) ((c.edge ok).flip.lowerBound k.toNat)
  | _ => .keep

@[inline] def Slice.atPC (s : Slice) (pc : Nat) : Names := ⟨s.names.size,s.names[pc]?.getD {}⟩

def Slice.transfer (s : Slice) (pc dst : Nat) (op : Op) (ok : Bool) : EdgeTransfer :=
  let writes := Range.writtenSlots ok op
  let before := s.atPC pc
  let action := operation before ok op
  ⟨⟨writes.map (·.flatMap fun i => [.result i,.extent i]),
    if action.operands.all s.tracksOperand then action else .keep⟩,writes,before,s.atPC dst⟩

def Slice.exits (s : Slice) (pc : Nat) (op : Op) (yes no : Nat) :=
  let good := s.transfer pc yes op true
  let bad := s.transfer pc no op false
  if yes == no && good.effect == bad.effect && good.writes == bad.writes then [(yes,good)] else [(yes,good),(no,bad)]

def Slice.jump (s : Slice) (pc dst : Nat) : EdgeTransfer :=
  ⟨⟨some [],.keep⟩,some [],s.atPC pc,s.atPC dst⟩

def Slice.project (s : Slice) (p : CheckedProc) := p.code.mapIdx fun pc ins =>
  match ins with
  | .jump dst => [(dst,s.jump pc dst)]
  | .step op yes no => s.exits pc op yes no
  | _ => []

def propagate (graph : Array (List (Nat × EdgeTransfer))) (pc : Nat) (input : Facts) :=
  (graph[pc]?.getD []).map fun (dst,t) => (dst,t.apply input)

/-- A projection retains only changes of incoming facts in source order.
    All widths, loop-entry queries and diagnostic walks share these states. -/
structure States where
  size : Nat
  changes : Array (Nat × Option Facts)

private def States.ofArray (table : Array (Option Facts)) : States := Id.run do
  let mut changes := #[]
  let mut previous := none
  for h : pc in [:table.size] do
    let value := table[pc]
    unless value == previous do
      changes := changes.push (pc,value)
      previous := value
  return ⟨table.size,changes⟩

def States.atPC (states : States) (pc : Nat) : Option Facts := Id.run do
  if pc ≥ states.size then return none
  let mut lo := 0
  let mut hi := states.changes.size
  while lo < hi do
    let mid := (lo+hi)/2
    if states.changes[mid]!.1 ≤ pc then lo := mid+1 else hi := mid
  if lo == 0 then return none
  return states.changes[lo-1]!.2

def States.expand (s : States) := Array.ofFn fun pc : Fin s.size => s.atPC pc

theorem States.lookup (s : States) {pc : Nat} {f : Facts}
    (hit : s.expand[pc]?.join = some f) : s.atPC pc = some f := by
  by_cases h : pc < s.size
  · simpa [expand,Array.getElem?_eq_getElem,h] using hit
  · have outside : ¬pc < s.expand.size := by simpa [expand] using h
    simp [getElem?_neg s.expand pc outside] at hit

structure Certificate (p : CheckedProc) where
  basis : Slice
  states : States
  closed : Analysis.closedBy Facts.coveredBy {} (propagate (basis.project p)) states.expand = true

structure Answers (p : CheckedProc) where
  facts : Std.HashMap (Nat × Value × Value) Nat := {}
  certified : ∀ pc hi lo k, facts[(pc,hi,lo)]? = some k →
    ∃ c : Certificate p, c.basis.tracks lo = true ∧ c.basis.tracks hi = true ∧
      ∃ f, c.states.atPC pc = some f ∧
        f.bound (atNames (c.basis.atPC pc) lo) (atNames (c.basis.atPC pc) hi) = some k := by simp

structure Replay (p : CheckedProc) where
  certificates : Value → Value → List (Certificate p)
  query : Array Demand → Answers p → Answers p
  known : Std.HashSet (Nat × Value × Value) := {}

structure Plan (p : CheckedProc) where
  certificates : List (Certificate p) := []
  projectedEdges : Nat := 0
  visits : Nat := 0
  /-- A further client can replay the original slices that track its endpoints. -/
  additional : Option (Replay p) := none
  /-- A successful answer remembered at a demanded site. Its dense proof is
      erased after certification and can be replayed for inspection. -/
  answers : Answers p := {}
  replayCount : Nat := 0
  unobserved : Std.HashSet Nat := {}

def Plan.certificatesFor (plan : Plan p) (hi lo : Value) :=
  plan.certificates ++ (plan.additional.map (·.certificates hi lo)).getD []

private def established (c : Certificate p) (pc : Nat) (high low : Value) (width : Nat) :=
  c.basis.tracks low && c.basis.tracks high &&
    (c.states.atPC pc).any (fun f => (f.bound (atNames (c.basis.atPC pc) low) (atNames (c.basis.atPC pc) high)).any (width ≤ ·))

/-- A positive gap to an extent which no slice can observe is absent from
    the inductive relation. Zero-width/reflexive queries still use the solver. -/
private def lacksExtent (plan : Plan p) (high : Value) (width : Nat) := match high with
  | .extent i => width != 0 && plan.unobserved.contains i
  | _ => false

def Plan.proveGap (plan : Plan p) (pc : Nat) (high low : Value) (width : Nat) : Bool :=
  (plan.answers.facts[(pc,high,low)]?).any (width ≤ ·) || plan.certificates.any (established · pc high low width) ||
    (!lacksExtent plan high width && !(plan.additional.any (·.known.contains (pc,high,low))) &&
      plan.additional.any (fun extra => (extra.certificates high low).any (established · pc high low width)))

theorem Plan.witness (plan : Plan p) (hit : plan.proveGap pc high low width = true) :
    ∃ c : Certificate p, established c pc high low width = true := by
  rcases Bool.or_eq_true_iff.mp hit with first | other
  · rcases Bool.or_eq_true_iff.mp first with saved | direct
    · cases h : plan.answers.facts[(pc,high,low)]? with
      | none => simp [h] at saved
      | some k =>
        obtain ⟨c,lo,hi,f,atPC,bound⟩ := plan.answers.certified _ _ _ _ h
        exact ⟨c, by simpa [established,lo,hi,atPC,bound,h] using saved⟩
    · obtain ⟨c,_,h⟩ := List.any_eq_true.mp direct
      exact ⟨c,h⟩
  · have other := (Bool.and_eq_true_iff.mp other).2
    cases h : plan.additional with
    | none => simp [h] at other
    | some extra =>
      obtain ⟨c,_,proof⟩ := List.any_eq_true.mp (show (extra.certificates high low).any _ = true by simpa [h] using other)
      exact ⟨c,proof⟩

def Plan.proves (plan : Plan p) (q : Demand) := plan.proveGap q.pc q.high q.low q.width

private def solve (p : CheckedProc) (uses : Array Demand) (basis : Slice) : Plan p := Id.run do
  let graph := basis.project p
  let edges := graph.foldl (fun n row => n+row.length) 0
  let transfer := propagate graph
  let widths := uses.foldl (fun ws u => ws.insert u.width) ([] : List Nat)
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
  if lo : c.basis.tracks u.low then if hi : c.basis.tracks u.high then
    match atPC : c.states.atPC u.pc with
    | none => s
    | some f => match bound : f.bound (atNames (c.basis.atPC u.pc) u.low) (atNames (c.basis.atPC u.pc) u.high) with
      | none => s
      | some k =>
        if (s.facts[(u.pc,u.high,u.low)]?).any (k ≤ ·) then s else
        ⟨s.facts.insert (u.pc,u.high,u.low) k,by
          intro pc high low width found
          rw [Std.HashMap.getElem?_insert] at found
          split at found
          · rename_i same
            have eq := beq_iff_eq.mp same
            simp only [Prod.mk.injEq] at eq
            obtain ⟨rfl,rfl,rfl⟩ := eq
            cases found
            exact ⟨c,lo,hi,f,atPC,bound⟩
          · exact s.certified _ _ _ _ found
        ⟩
  else s else s

private structure DemandSlice where
  uses : Array Demand
  basis : Slice

private def demandSlices (p : CheckedProc) (uses : Array Demand) : Array DemandSlice := Id.run do
  if uses.isEmpty then return #[]
  let dependencies := SSA.Dependencies.build p.graph
  let mut pending := [uses]
  let mut slices := #[]
  while true do
    let batch :: rest := pending | break
    pending := rest
    let some basis := slice p dependencies batch | continue
    unless basis.complete do
      if let some (a,b) := splitDemands batch then
        pending := a :: b :: pending
        continue
    slices := slices.push (⟨batch,basis.toSlice⟩ : DemandSlice)
  return slices

private def replaySlices (p : CheckedProc) (slices : Array DemandSlice) (hi lo : Value) :=
  slices.toList.reverse.flatMap fun batch =>
    if batch.basis.tracks hi && batch.basis.tracks lo then (solve p batch.uses batch.basis).certificates else []

private def replay (p : CheckedProc) (slices : Thunk (Array DemandSlice)) : Replay p where
  certificates hi lo := replaySlices p slices.get hi lo
  query uses answers := Id.run do
    let mut result := answers
    for batch in slices.get do
      let relevant := uses.filter (fun u => batch.basis.tracks u.high && batch.basis.tracks u.low)
      if !relevant.isEmpty then
        for c in (solve p batch.uses batch.basis).certificates do
          result := relevant.foldl (fun a u => a.remember c u) result
    return result

/-- Replay once per original slice for new query sites. Remember strongest
    bounds and misses, retaining no additional certificates. -/
def Plan.atSites (plan : Plan p) (uses : Array Demand) : Plan p := Id.run do
  let some extra := plan.additional | return plan
  let basic := {plan with additional := none}
  let needed := uses.filter fun u => !extra.known.contains (u.pc,u.high,u.low) &&
    !lacksExtent plan u.high u.width && !basic.proves u
  if needed.isEmpty then return plan
  let known := needed.foldl (fun ks u => ks.insert (u.pc,u.high,u.low)) extra.known
  return {plan with answers := extra.query needed plan.answers, additional := some {extra with known}}

/-- For a fixed set of query sites, remember the strongest answer from
    every slice tracking each pair. A missing or narrower answer then
    needs no replay. The dense certificate is discarded after each slice. -/
private def relational (p : CheckedProc) (uses : Array Demand) (closedDemands : Bool := false) : Plan p := Id.run do
  let slices := demandSlices p uses
  if slices.isEmpty then return {}
  if let [single] := slices.toList then return solve p single.uses single.basis
  let mut answers : Answers p := {}
  let mut edges := 0
  let mut visits := 0
  for batch in slices do
    let part := solve p batch.uses batch.basis
    edges := edges+part.projectedEdges
    visits := visits+part.visits
    for c in part.certificates do
      answers := (if closedDemands then uses else batch.uses).foldl (fun a u => a.remember c u) answers
  return {
    answers
    replayCount := slices.size
    projectedEdges := edges
    visits := visits
    additional := if closedDemands then none else some (replay p (Thunk.pure slices))}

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

private def analyzeDemands (p : CheckedProc) (uses : Array Demand) (closedDemands : Bool) : Plan p := Id.run do
  if uses.isEmpty then return {}
  let endpoints := uses.foldl (fun (set : Std.HashSet Value) u => set.insert u.high |>.insert u.low) {}
  if endpoints.size ≤ Analysis.factLimit then return relational p uses closedDemands
  let direct := localFacts p uses
  if direct.certificates.isEmpty then return relational p uses closedDemands
  let missing := uses.filter fun u => !direct.proves u
  if missing.size == uses.size then return relational p uses closedDemands
  let dependencies := SSA.Dependencies.build p.graph
  let unobserved := missing.foldl (fun (set : Std.HashSet Nat) u => match u.high with
    | .extent i => if !dependencies.observes (({} : Std.HashSet Nat).insert i) then set.insert i else set
    | _ => set) {}
  let rest := relational p (missing.filter fun u => match u.high with
    | .extent i => !unobserved.contains i | _ => true)
  let original := Thunk.mk fun _ => demandSlices p uses
  return {
    unobserved
    certificates := direct.certificates ++ rest.certificates
    projectedEdges := direct.projectedEdges + rest.projectedEdges
    visits := direct.visits + rest.visits
    additional := some (replay p original)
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
