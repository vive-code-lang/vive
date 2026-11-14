-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Difference
import Vive.Analysis.Flow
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
private def slice (p : CheckedProc) (uses : Array Demand) : Option Projection := Id.run do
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
  unless scalarGoal || p.graph.sites.any (fun site => match site.instruction with
      | .step (.len _ b) .. | .step (.openWindow b ..) .. => extents.contains b.home
      | _ => false) do return none
  let dependencies := SSA.Dependencies.build p.graph extents
  let (tracked,complete) := dependencies.slice roots words (Analysis.factLimit - extents.size)
  return some ⟨⟨tracked,extents,p.graph.values⟩,complete⟩

def Slice.tracks (s : Slice) : Value → Bool
  | .zero => true | .word i => s.words.contains i | .extent i => s.extents.contains i
  | _ => false

private def Slice.tracksOperand (s : Slice) : Value → Bool
  | .result i | .version i _ => s.words.contains i
  | v => s.tracks v

def operation (names : Names) (ok : Bool) : Op → Action
  | .len d v => if d != v then .establish (.result d) (.extent v) 0 else .keep
  | .openWindow d _ _ (.lit n) => if ok then .establish .zero (.extent d) n.toNat else .keep
  | .openWindow d _ _ (.reg n) => if ok then .establish (key names n) (.extent d) 0 else .keep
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

structure Certificate (p : CheckedProc) where
  basis : Slice
  table : Array (Option Facts)
  closed : Analysis.closed {} meet (propagate (basis.project p)) table = true

structure Plan (p : CheckedProc) where
  certificates : List (Certificate p) := []
  projectedEdges : Nat := 0
  visits : Nat := 0

def Plan.proveGap (plan : Plan p) (pc : Nat) (high low : Value) (width : Nat) : Bool :=
  plan.certificates.any fun c => c.basis.tracks low && c.basis.tracks high &&
    c.table[pc]?.join.any (fun f => (f.bound (atNames (c.basis.atPC pc) low) (atNames (c.basis.atPC pc) high)).any (width ≤ ·))

def Plan.proves (plan : Plan p) (q : Demand) := plan.proveGap q.pc q.high q.low q.width

private def solve (p : CheckedProc) (uses : Array Demand) (basis : Slice) : Plan p := Id.run do
  let graph := basis.project p
  let edges := graph.foldl (fun n row => n+row.length) 0
  let transfer := propagate graph
  let widths := uses.foldl (fun ws u => ws.insert u.width) ([] : List Nat)
  let merge := fun pc dst => if dst ≤ pc then widen widths else meet
  let (visits,solution) := Analysis.iterate p.code.size {} merge transfer Analysis.inSourceOrder
  let some table := solution | return {projectedEdges := edges, visits}
  if closed : Analysis.closed {} meet transfer table then
    return ⟨[⟨basis,table,closed⟩],edges,visits⟩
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

/-- Share the solve across a procedure. Split demands only when their joint
    SSA projection is too wide. Each resulting table certifies its own facts. -/
def analyze (p : CheckedProc) (uses : Array Demand) : Plan p := Id.run do
  if uses.isEmpty then return {}
  let mut pending := [uses]
  let mut result : Plan p := {}
  while !pending.isEmpty do
    let batch :: rest := pending | break
    pending := rest
    let some basis := slice p batch | continue
    unless basis.complete do
      if let some (a,b) := splitDemands batch then
        pending := a :: b :: pending
        continue
    let part := solve p batch basis.toSlice
    result := ⟨part.certificates ++ result.certificates,
      result.projectedEdges + part.projectedEdges, result.visits + part.visits⟩
  return result

def planAccesses (p : CheckedProc) (resolved : Nat → Bool := fun _ => false) : Plan p := Id.run do
  let mut uses := #[]
  for pc in [:p.code.size] do
    if let some u := access pc p.code[pc]! then
      unless resolved pc do uses := uses.push u
  return analyze p uses

end Vive.Core.GapPlan
