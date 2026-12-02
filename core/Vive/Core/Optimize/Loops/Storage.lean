-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.Optimize.Loops.Storage.Reference
import Vive.Core.Optimize.Loops.Storage.Cursor
import Vive.Core.Optimize.Loops.Storage.Producers
import Vive.Core.Optimize.EffectSummary

namespace Vive.Core.Loops.Storage

structure Sites extends Probe where
  issuance : Issuance
  deriving BEq, Inhabited, Repr

def Sites.liveLinks (s : Sites) := s.issuance == .proved

def Sites.missingLivenessReason? (s : Sites) := s.issuance.reason?

structure Plan (p : CheckedProc) where
  sites : Array Sites := #[]
  checked : ∀ s ∈ sites, Cursor.checked p s.toProbe s.liveLinks := by simp
  deriving Repr

instance : Inhabited (Plan p) := ⟨{}⟩

/-- Only the branch where the metadata covers every head and cell successor
can consume these facts. An unissued collection retains its slot check. -/
def Plan.guardAt? (plan : Plan p) (pc : Nat) : Option Sites :=
  plan.sites.find? fun s => s.metadata == pc || (s.cell == pc && s.liveLinks)

structure Prepared where
  byProcedure : Std.HashMap String Sites := {}
  deriving Inhabited

private def potential (p : CheckedProc) :=
  p.code.any (fun i => i matches .step (.borrowCell ..) ..) &&
    p.code.any (fun i => i matches .step (.borrow _ _ ⟨_,_ :: _⟩) ..) &&
    p.code.any (fun i => i matches .step (.load ..) ..)

def prepare (graph : Checked) (root : String) (effects : EffectPlan)
    (bounds : Std.HashMap String (Array Bool) := {}) : Prepared := Id.run do
  unless graph.procs.any potential do return {}
  let reads := fun name => (effects.summary name).readOnly
  let procs := Std.HashMap.ofList <| graph.procs.map fun p =>
    (p.decl.name,Procedure.ofBody p reads (bounds.getD p.decl.name #[]))
  let probes := procs.toList.filterMap fun (name,p) => p.probe.map fun probe => (name,probe)
  let schemas := (probes.map fun (_,probe) => probe.schema).eraseDups
  let issuances := schemas.map fun s => (s,assess graph procs root s)
  return ⟨Std.HashMap.ofList <| probes.filterMap fun (name,probe) => do
    return (name,⟨probe,← issuances.lookup probe.schema⟩)⟩

/-- The worker comes from the graph that issued these facts at its checked PCs. -/
def select (prepared : Prepared) (p : CheckedProc) (effects : EffectPlan) : Plan p := Id.run do
  let some s := prepared.byProcedure[p.decl.name]? | return {}
  let reads := fun name => (effects.summary name).readOnly
  unless (Procedure.ofBody p reads #[]).probe == some s.toProbe do return {}
  if ok : Cursor.checked p s.toProbe s.liveLinks then
    return ⟨#[s],by simpa using ok⟩
  return {}

end Vive.Core.Loops.Storage
