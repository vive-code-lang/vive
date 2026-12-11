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

private abbrev State := List (String × Points)
private def table (s : State) : Table := ⟨Std.HashMap.ofList s⟩

private def extend (prev : Row) (need : Need) : Row := prev.mapIdx (fun i m => m ||| need i)

private def start (q : CheckedProc) (root : String) : Points :=
  let zeros := Array.replicate q.decl.slots.length 0
  let exit_ := if q.decl.name = root then extend zeros (public q.decl) else zeros
  ⟨Array.replicate q.code.size zeros,exit_,exit_⟩

private def returns (p : Checked) (t : Table) : Std.HashMap String (Row × Row) := Id.run do
  let mut exits := {}
  for q in p.procs do
    let point := t q.decl.name
    for ins in q.code do
      let .step (.call child _ args _) y n := ins | continue
      let old := t child
      let (yes,no) := exits.getD child (old.success,old.refusal)
      let wants := fun pc => returning args (Row.need (point.atPC pc))
      exits := exits.insert child (extend yes (wants y),extend no (wants n))
  return exits

/-- Propagate the current exit and callee demands back through one worker. -/
private def localDemands (q : CheckedProc) (t : Table) (now : Points) : Points :=
  let transfer := fun pc labels =>
    let points := {now with labels}
    extend (points.atPC pc) (points.required t q.code[pc]!)
  let labels := Analysis.Backward.solve q.code.size (fun pc => q.code[pc]!.successors) transfer now.labels
  {now with labels}

private def propagate (p : Checked) (s : State) : State :=
  let t := table s
  let out := returns p t
  p.procs.map fun q =>
    let name := q.decl.name
    let now := t name
    let (yes,no) := out.getD name (now.success,now.refusal)
    (name,localDemands q t ⟨now.labels,yes,no⟩)

private def iterate (p : Checked) : Nat → State → State
  | 0,s => s
  | n+1,s =>
    let next := propagate p s
    if next == s then s else iterate p n next

/-- Each row has at most 64 unset bits per declared slot to propagate. -/
def closure (p : Checked) (root : String) : Table :=
  let bits := p.procs.foldl (fun n q => n + (q.code.size+2) * q.decl.slots.length * 64) 0
  table (iterate p bits (p.procs.map fun q => (q.decl.name,start q root)))

def audit (p : Checked) (root : String) (r : Reads) : Option (Certificate p root r) :=
  validate p root r (closure p root)

end Vive.Core.BitDemand.Flow
