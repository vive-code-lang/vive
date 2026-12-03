-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.Optimize.Loops.Storage.Reference
import Vive.Core.Optimize.Loops.Storage.Carry
import Vive.Core.Optimize.Loops.Storage.Producers
import Vive.Core.Optimize.EffectSummary

namespace Vive.Core.Loops.Storage

structure Sites extends Probe where
  linkedIndex : Bool
  readAhead : Bool
  /-- Whole-graph mutation analysis is advisory. Only loop inspection
      requests it. Sparse cells retain their capacity and occupancy test. -/
  publications : Thunk Issuance

def Sites.cellReason (s : Sites) : String :=
  if !s.linkedIndex then "the borrow does not follow a proved nonzero link" else
    s.publications.get.reason?.getD "the recognized publications lack a proof of link preservation"

structure Plan (p : CheckedProc) where
  sites : Array Sites := #[]
  checked : ∀ s ∈ sites, Cursor.checked p s.toProbe s.linkedIndex := by simp
  carries : ∀ s ∈ sites, s.readAhead = Cursor.carries p s.toProbe := by simp

instance : Inhabited (Plan p) := ⟨{}⟩

/-- The flag applies only to the directory's metadata read. -/
def Plan.guardAt? (plan : Plan p) (pc : Nat) : Option Sites :=
  plan.sites.find? (·.metadata == pc)

abbrev Prepared := Std.HashMap String Issuance

def prepare (graph : Checked) (root : String) (effects : EffectPlan)
    (bounds : Std.HashMap String (Array Bool) := {}) : Prepared := Id.run do
  let reads := fun name => (effects.summary name).readOnly
  let procs := Std.HashMap.ofList <| graph.procs.map fun p =>
    (p.decl.name,Procedure.ofBody p reads (bounds.getD p.decl.name #[]))
  let probes := procs.toList.filterMap fun (name,p) => p.probe.map fun probe => (name,probe)
  let schemas := (probes.map fun (_,probe) => probe.schema).eraseDups
  let issuances := schemas.map fun s => (s,assess graph procs root s)
  return Std.HashMap.ofList <| probes.filterMap fun (name,probe) => do
    return (name,← issuances.lookup probe.schema)

/-- Raw frame effects validate the actual selected address. Reading a
    link never proves that its target still contains a resident. -/
def select (prepared : Thunk Prepared) (p : CheckedProc) (effects : EffectPlan) : Plan p := Id.run do
  let reads := fun name => (effects.summary name).readOnly
  let some probe := (Procedure.ofBody p reads #[]).probe | return {}
  let some checked := Cursor.certify? p probe | return {}
  let publications := Thunk.mk fun _ => prepared.get.getD p.decl.name .openRepresentation
  return ⟨#[⟨probe,checked.linkedIndex,checked.readAhead,publications⟩],
    by simpa using checked.fits,by simpa using checked.next⟩

end Vive.Core.Loops.Storage
