-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Difference
import Vive.Analysis.Flow
import Vive.Core.WrittenSlots
import Vive.Core.Optimize.IndexedAccess

namespace Vive.Core.GapPlan
open Vive.Analysis.Difference

structure Demand where
  pc : Nat
  high : Value
  low : Value
  width : Nat
  deriving Inhabited

def access (pc : Nat) (ins : Instr) : Option Demand := do
  let a ← Optimizer.Access.atInstr ins
  guard (a.kind != .host)
  return match a.index with
    | .reg i => ⟨pc,.extent a.owner,.word i,a.width⟩
    | .lit i => ⟨pc,.extent a.owner,.zero,i.toNat+a.width⟩

structure Slice where
  words : Std.HashSet Nat
  extents : Std.HashSet Nat

/-- Slice scalar dependencies from queried indices and the words measuring
    queried extents. Untracked operands cannot introduce an inequality. -/
private def slice (p : CheckedProc) (uses : Array Demand) : Option Slice := Id.run do
  let mut extents : Std.HashSet Nat := {}
  let mut pending := []
  let mut scalarGoal := false
  for u in uses do
    for v in [u.low,u.high] do
      match v with
      | .word i => pending := i :: pending
      | .extent i => extents := extents.insert i
      | .zero => pure ()
    unless u.high matches .extent _ do scalarGoal := true
  let mut measured := false
  for ins in p.code do
    if let .step (.len d v) .. := ins then
      if extents.contains v then
        pending := d :: pending
        measured := true
  unless measured || scalarGoal do return none
  let mut links : Std.HashMap Nat (List Nat) := {}
  let connect := fun (links : Std.HashMap Nat (List Nat)) a b =>
    (links.alter a (fun xs => b :: xs.getD [])).alter b fun xs => a :: xs.getD []
  for ins in p.code do
    match ins with
    | .step (.set d (.reg s)) .. | .step (.bin .add d (.reg s) (.lit _)) ..
    | .step (.bin .add d (.lit _) (.reg s)) .. | .step (.cmp _ (.reg d) (.reg s)) .. =>
      links := connect links d s
    | .step (.bin .sub d (.reg high) (.reg low)) .. => links := connect (connect links d low) d high
    | _ => pure ()
  let mut words : Std.HashSet Nat := {}
  while !pending.isEmpty do
    let i :: rest := pending | break
    pending := rest
    unless words.contains i do
      if words.size + extents.size ≥ Analysis.factLimit then return none
      words := words.insert i
      pending := links.getD i [] ++ pending
  return some ⟨words,extents⟩

def Slice.tracks (s : Slice) : Value → Bool
  | .zero => true | .word i => s.words.contains i | .extent i => s.extents.contains i

def operation (ok : Bool) : Op → Action
  | .len d v => if d != v then .measure d v else .keep
  | .set d (.lit k) => if k == 0 then .zero d else .keep
  | .set d (.reg src) => if d != src then .copy d src else .keep
  | .bin .sub d (.reg hi) (.reg lo) => if d != lo && d != hi then .subtract d lo hi else .keep
  | .bin .add d (.reg src) (.lit k) | .bin .add d (.lit k) (.reg src) => .advance d src k.toNat
  | .cmp c (.reg a) (.reg b) => .compare a b (c.edge ok)
  | .cmp c (.reg a) (.lit k) => .lower a ((c.edge ok).lowerBound k.toNat)
  | .cmp c (.lit k) (.reg a) => .lower a ((c.edge ok).flip.lowerBound k.toNat)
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
