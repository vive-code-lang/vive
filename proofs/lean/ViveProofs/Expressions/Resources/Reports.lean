-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Resources.Roles
import ViveProofs.Diagnostics.Alignment
import ViveProofs.Diagnostics.Linking.Provider
import ViveProofs.Divergence.Stuck
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Inert

/-! A source supplier can raise a fault or stop at a blocked operation.
    Couple its response with the deployed one, including the diagnostic
    message at the authored fault site, memory and host state. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

open Reference
open Lexical.Owned.Exact.Interruption
variable {oracle : Provider.Oracle σ}

structure Reports (c : Verified src g name target) : Prop where
  forward : Diagnostics.Located src.suppliers c.labels.workers
  backward : Diagnostics.Located c.labels.workers src.suppliers
  names : Diagnostics.Linking.Retains c.labels.workers g c.labels.target

def Verified.reports (c : Verified src g name target) : Result (PLift (Reports c)) := do
  let forward ← Diagnostics.locate src.suppliers c.labels.workers
  let backward ← Diagnostics.locate c.labels.workers src.suppliers
  if names : Diagnostics.Linking.Retains c.labels.workers g c.labels.target then
    return ⟨⟨forward.down,backward.down,names⟩⟩
  throw "a deployed diagnostic differs from the source worker"

private theorem transfer (both : Coupled p q) (located : Diagnostics.Located p q)
    (issue : SupplyFailure p policy oracle n args m h cause out k) : SupplyFailure q policy oracle n args m h cause out k := by
  cases issue with
  | native found leaf absent =>
    obtain ⟨b,hit,same,_⟩ := both.1 (by simpa using Provider.resolved found)
    exact .native (by rw [Machine.findProc,hit]) (same.symm.trans leaf) absent
  | @worker a _ _ _ found internal run =>
    have hit : p.findProc? n = some a := by simpa using Provider.resolved found
    have loc : a.decl.nativeLeaf = none := by simpa using internal
    obtain ⟨b,other,same,⟨f⟩⟩ := both.1 hit
    refine .worker (by rw [Machine.findProc,other]) (same ▸ internal) ?_
    cases cause with
    | fault why =>
      exact Provider.Interrupted.fault_iff.mpr (located.execution f hit other loc (Provider.Interrupted.fault_iff.mp run))
    | blocked =>
      obtain ⟨_,_,_,⟨rev⟩⟩ := both.2 other
      have local_ : (q.findProc? n).any (·.decl.nativeLeaf.isNone) = true := by rw [other]; simp [←same,loc]
      exact Provider.Interrupted.blocked_iff.mpr ((Divergence.aligned_stalls_iff f rev local_ hit other).mp
        (Provider.Interrupted.blocked_iff.mp run))

theorem Reports.supplier {c : Verified src g name target} (same : Reports c) (policy : RunPolicy) (oracle : Provider.Oracle σ) :
    SupplyFailure src.suppliers policy oracle = SupplyFailure c.labels.workers policy oracle := by
  funext n xs m h cause out k
  exact propext ⟨transfer c.coupled same.forward,transfer ⟨c.coupled.2,c.coupled.1⟩ same.backward⟩

theorem Reports.outer {c : Verified src g name target} (same : Reports c) :
    Provider.Interrupted c.labels.workers policy oracle (Machine.frame c.lexical args) [] m h cause out k ↔
      Provider.Interrupted g policy oracle (Machine.frame c.worker args) [] m h cause out k := by
  cases cause with
  | fault why =>
    rw [Provider.Interrupted.fault_iff,Provider.Interrupted.fault_iff]
    exact same.names.fault_iff c.link c.entry c.deployed
  | blocked =>
    rw [Provider.Interrupted.blocked_iff,Provider.Interrupted.blocked_iff]
    exact Divergence.linked_stalls_iff c.link c.entry c.deployed

end ViveProofs.Expressions.Resources
