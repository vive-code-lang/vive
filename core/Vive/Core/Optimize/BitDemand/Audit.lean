-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.BitDemand.Flow

/-! Reconstruct demands over mutable slots for an already selected
    program. Validation checks closure on the raw graph and compares
    each load to its selected footprint. Compilation uses its own SSA
    analysis, independently of this audit. -/
namespace Vive.Core.BitDemand.Flow

def validate (p : Checked) (root : String) (r : Reads) (t : Table) : Option (Certificate p root r) :=
  if sites : ∀ q ∈ p.procs, sound r t q then
    if out : ∀ q ∈ p.procs, q.decl.name = root → exposed t q then some ⟨t,sites,out⟩
    else none
  else none

private def extend (prev : Row) (need : Need) : Row := prev.mapIdx (fun i m => m ||| need i)

private def start (q : CheckedProc) (root : String) : Points :=
  let zeros := Array.replicate q.decl.slots.length 0
  let exit_ := if q.decl.name = root then extend zeros (public q.decl) else zeros
  ⟨Array.replicate q.code.size zeros,exit_,exit_⟩

/-- Propagate the current exit and callee demands back through one worker. -/
private def localDemands (q : CheckedProc) (t : Table) (now : Points) : Points :=
  let transfer := fun pc labels =>
    let points := {now with labels}
    extend (points.atPC pc) (points.required t q.code[pc]!)
  let labels := Analysis.Backward.solve q.code.size (fun pc => q.code[pc]!.successors) transfer now.labels
  {now with labels}

private abbrev Parents := Std.HashMap String (List String)

private def callers (p : Checked) : Parents :=
  p.procs.foldl (fun parents q => q.code.foldl (fun m ins => match ins with
    | .step (.call child ..) .. => m.alter child (fun old => some (q.decl.name :: old.getD []))
    | _ => m) parents) {}

private structure Round where
  table : Table
  pending : Std.HashSet String := {}

/-- A growing entry mask schedules callers. A change to either requested
    exit schedules the callee. Each worker is visited once per round. -/
private def visit (parents : Parents) (s : Round) (q : CheckedProc) : Round := Id.run do
  let name := q.decl.name
  let old := s.table name
  let now := localDemands q s.table old
  let mut pending := s.pending
  if now.atPC 0 != old.atPC 0 then
    for caller in parents.getD name [] do pending := pending.insert caller
  let mut rows := s.table.procedures.insert name now
  for ins in q.code do
    let .step (.call child _ args _) y n := ins | continue
    let prior := rows.getD child {}
    let wants := fun pc => returning args (now.atPC pc).need
    let success := extend prior.success (wants y)
    let refusal := extend prior.refusal (wants n)
    if success != prior.success || refusal != prior.refusal then
      rows := rows.insert child {prior with success,refusal}
      pending := pending.insert child
  return ⟨⟨rows⟩,pending⟩

private def iterate (workers : Std.HashMap String CheckedProc) (parents : Parents) : Nat → Round → Table
  | 0,s => s.table
  | n+1,s =>
    if s.pending.isEmpty then s.table else
    let next := s.pending.fold (init := {table := s.table}) fun r name => visit parents r (workers.get! name)
    iterate workers parents n next

/-- Each row has at most 64 unset bits per declared slot to propagate. -/
def closure (p : Checked) (root : String) : Table :=
  let bits := p.procs.foldl (fun n q => n + (q.code.size+2) * q.decl.slots.length * 64) 0
  let rows := Std.HashMap.ofList (p.procs.map fun q => (q.decl.name,start q root))
  iterate p.proceduresByName (callers p) bits ⟨⟨rows⟩,Std.HashSet.ofList rows.keys⟩

def audit (p : Checked) (root : String) (r : Reads) : Option (Certificate p root r) :=
  validate p root r (closure p root)

end Vive.Core.BitDemand.Flow
