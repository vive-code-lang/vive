-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Storage.Plan
import Vive.Core.Optimize.Loops.Storage.Producers
import Vive.Core.Optimize.EffectSummary

namespace Vive.Core.Loops.Storage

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
