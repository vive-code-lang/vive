-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Difference
import Vive.Analysis.Flow
import Vive.Core.WrittenSlots
import Vive.Core.Optimize.IndexedAccess
import Vive.Core.SSA.Dependencies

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

/-- Trace queried indices, extents, guards and join arguments through the
    checked SSA body. The certificate is stated over its frame allocation. -/
private def slice (p : CheckedProc) (uses : Array Demand) : Option Slice := Id.run do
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
      | .zero => pure ()
    unless u.high matches .extent _ do scalarGoal := true
  unless scalarGoal || p.graph.sites.any (fun site => match site.instruction with
      | .step (.len _ b) .. | .step (.openWindow b ..) .. => extents.contains b.home
      | _ => false) do return none
  let dependencies := SSA.Dependencies.build p.graph extents
  let some tracked := dependencies.slice roots words (Analysis.factLimit - extents.size) | return none
  return some ⟨tracked,extents⟩

def Slice.tracks (s : Slice) : Value → Bool
  | .zero => true | .word i => s.words.contains i | .extent i => s.extents.contains i

def operation (ok : Bool) : Op → Action
  | .len d v => if d != v then .establish (.word d) (.extent v) 0 else .keep
  | .openWindow d _ _ (.lit n) => if ok then .establish .zero (.extent d) n.toNat else .keep
  | .openWindow d _ _ (.reg n) => if ok && d != n then .establish (.word n) (.extent d) 0 else .keep
  | .set d (.lit k) => if k == 0 then .establish (.word d) .zero 0 else .keep
  | .set d (.reg src) => if d != src then .copy d src else .keep
  | .bin .sub d (.reg src) (.lit k) => .retreat d src k.toNat
  | .bin .sub d (.reg hi) (.reg lo) => if d != lo && d != hi then .subtract d lo hi else .keep
  | .bin .add d (.reg src) (.lit k) | .bin .add d (.lit k) (.reg src) => .advance d src k.toNat
  | .cmp c (.reg a) (.reg b) => .compare a b (c.edge ok)
  | .cmp c (.reg a) (.lit k) => .establish .zero (.word a) ((c.edge ok).lowerBound k.toNat)
  | .cmp c (.lit k) (.reg a) => .establish .zero (.word a) ((c.edge ok).flip.lowerBound k.toNat)
  | _ => .keep

/-- Project both reads and writes once. An unrelated frame write becomes
    an identity transfer in the worklist and its closure check. -/
def Slice.transfer (s : Slice) (op : Op) (ok : Bool) : Transfer :=
  let writes := (Range.writtenSlots ok op).map fun xs =>
    xs.filter fun i => s.words.contains i || s.extents.contains i
  let a := operation ok op
  ⟨writes,if a.operands.all s.tracks then a else .keep⟩

def Slice.exits (s : Slice) (op : Op) (yes no : Nat) :=
  let good := s.transfer op true
  let bad := s.transfer op false
  if yes == no && good == bad then [(yes,good)] else [(yes,good),(no,bad)]

def Slice.project (s : Slice) (p : CheckedProc) := p.code.map fun ins =>
  match ins with
  | .jump dst => [(dst, (⟨some [],.keep⟩ : Transfer))]
  | .step op yes no => s.exits op yes no
  | _ => []

def propagate (graph : Array (List (Nat × Transfer))) (pc : Nat) (input : Facts) :=
  (graph[pc]?.getD []).map fun (dst,t) => (dst,t.apply input)

structure Certificate (p : CheckedProc) where
  basis : Slice
  table : Array (Option Facts)
  closed : Analysis.closed {} meet (propagate (basis.project p)) table = true

structure Plan (p : CheckedProc) where
  certificate : Option (Certificate p) := none
  projectedEdges : Nat := 0
  visits : Nat := 0

def Plan.proveGap (plan : Plan p) (pc : Nat) (high low : Value) (width : Nat) : Bool :=
  plan.certificate.any fun c => c.basis.tracks low && c.basis.tracks high &&
    c.table[pc]?.join.any (fun f => (f.bound low high).any (width ≤ ·))

def Plan.proves (plan : Plan p) (q : Demand) := plan.proveGap q.pc q.high q.low q.width

/-- Solve all requested mathematical gaps together at the checked procedure's PCs. -/
def analyze (p : CheckedProc) (uses : Array Demand) : Plan p := Id.run do
  if uses.isEmpty then return {}
  let some basis := slice p uses | return {}
  let graph := basis.project p
  let edges := graph.foldl (fun n row => n+row.length) 0
  let transfer := propagate graph
  let widths := uses.foldl (fun ws u => ws.insert u.width) ([] : List Nat)
  let merge := fun pc dst => if dst ≤ pc then widen widths else meet
  let (visits,solution) := Analysis.iterate p.code.size {} merge transfer Analysis.inSourceOrder
  let some table := solution | return {projectedEdges := edges, visits}
  if closed : Analysis.closed {} meet transfer table then
    return ⟨some ⟨basis,table,closed⟩,edges,visits⟩
  return {projectedEdges := edges, visits}

def planAccesses (p : CheckedProc) (resolved : Nat → Bool := fun _ => false) : Plan p := Id.run do
  let mut uses := #[]
  for pc in [:p.code.size] do
    if let some u := access pc p.code[pc]! then
      unless resolved pc do uses := uses.push u
  return analyze p uses

end Vive.Core.GapPlan
