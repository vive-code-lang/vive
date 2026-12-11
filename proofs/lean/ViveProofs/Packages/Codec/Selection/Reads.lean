-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Graph
import ViveProofs.Packages.Instances
import ViveProofs.Cost.KeyRequests.Sources

namespace ViveProofs.Packages.Codec.Select
open Vive.Core
open KeyLower

theorem pick (p : Checked) (n : String) : (graph p).procedure n = (p.procedure n).map worker := by
  unfold Checked.procedure; rw [declarations]; cases p.findProc? n <;> rfl

theorem method (p : Checked) (i : ProcInstance) : (graph p).selectMethod i = p.selectMethod i := by
  simp only [Checked.selectMethod,Checked.checkMethodBounds,pick,then_map]
  rfl

private theorem methods (p : Checked) : (graph p).selectCallees = p.selectCallees := by
  have eq : (graph p).selectMethod = p.selectMethod := funext (method p)
  unfold Checked.selectCallees; rw [eq]; rfl

private theorem targets (p : Checked) (i : ProcInstance) : Instances.targets (graph p) i = Instances.targets p i := by
  change (((graph p).procedure i.name >>= (·.calleesAt i.types)) >>= (graph p).selectCallees) =
    ((p.procedure i.name >>= (·.calleesAt i.types)) >>= p.selectCallees)
  rw [pick,then_map,methods]
  rfl

theorem instances (p : Checked) (roots : List ProcInstance) : (graph p).instancesFrom roots = p.instancesFrom roots := by
  rw [Instances.instances_eq,Instances.instances_eq,funext (targets p)]

theorem concrete (p : Checked) (entry : String) : concreteInstances (graph p) entry = concreteInstances p entry := by
  simp only [concreteInstances,discover,Checked.instanceReader,pick,then_map,instances]
  rfl

theorem code (q : CheckedProc) : (worker q).code = q.code := rfl
theorem reach (q : CheckedProc) : (worker q).reachable = q.reachable := rfl
theorem slot (q : CheckedProc) (i : Nat) : Check.slotAt (worker q).decl i = Check.slotAt q.decl i := by
  simp only [← Check.indexedSlot]; rfl
theorem params (q : CheckedProc) : (worker q).decl.params = q.decl.params := rfl
theorem types (p : Checked) : (graph p).records = p.records := rfl

theorem needed (p : Checked) (all : List ProcInstance) : KeyLower.requests (graph p) all = KeyLower.requests p all := by
  apply Cost.KeyRequests.requests_congr (types p)
  intro i _
  simp only [Cost.KeyRequests.events,pick]
  cases p.procedure i.name
  · rfl
  simp only [Except.map,Cost.KeyRequests.scans,code,Cost.KeyRequests.operands_eq,reach,Requests.argument,slot,params]

theorem reusable (p : Checked) (q : CheckedProc) : reusableBody (graph p) (worker q) = reusableBody p q := rfl

end ViveProofs.Packages.Codec.Select
