-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.Optimize.Loops.Storage.Reference
import Vive.Core.Optimize.Loops.Storage.Producers
import Vive.Core.Optimize.Loops.Effects

namespace Vive.Core.Loops.Storage

structure Sites extends Probe where
  issuance : Issuance
  deriving BEq, Inhabited, Repr

def Sites.liveLinks (s : Sites) := s.issuance == .proved

def Sites.missingLivenessReason? (s : Sites) := s.issuance.reason?

structure Plan (p : CheckedProc) where
  sites : Array Sites := #[]
  deriving Inhabited, Repr

/-- Only the branch where the metadata covers every head and cell successor
can consume these facts. An unissued collection retains its slot check. -/
def Plan.guardAt? (plan : Plan p) (pc : Nat) : Option Sites :=
  plan.sites.find? fun s => s.metadata == pc || (s.cell == pc && s.liveLinks)

structure Prepared where
  readOnly : String → Bool := fun _ => false
  schemas : List (Schema × Issuance) := []
  deriving Inhabited

private def potential (p : CheckedProc) :=
  p.code.any (fun i => i matches .step (.borrowCell ..) ..) &&
    p.code.any (fun i => i matches .step (.borrowField ..) ..) &&
    p.code.any (fun i => i matches .step (.load ..) ..)

def prepare (graph : Checked) (root : String) (effects : EffectPlan)
    (bounds : Std.HashMap String (Array Bool) := {}) : Prepared := Id.run do
  let candidates := graph.procs.filter potential
  if candidates.isEmpty then return {}
  let reads := fun name => (effects.summary name).readOnly
  let schemas := (candidates.filterMap fun q => (Probe.find? q reads).map (·.schema)).eraseDups
  if schemas.isEmpty then return {}
  let procs := Std.HashMap.ofList <| graph.procs.map fun p =>
    (p.decl.name,Procedure.ofBody p reads (bounds.getD p.decl.name #[]))
  return ⟨reads,schemas.map fun s => (s,assess graph procs root s)⟩

def select (prepared : Prepared) (p : CheckedProc) : Plan p := Id.run do
  if prepared.schemas.isEmpty || !potential p then return {}
  let some probe := Probe.find? p prepared.readOnly | return {}
  let some live := prepared.schemas.lookup probe.schema | return {}
  return ⟨#[⟨probe,live⟩]⟩

end Vive.Core.Loops.Storage
