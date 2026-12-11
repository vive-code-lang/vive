-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Debug.Optimization

/-! Worker cloning preserves formal and local slot declarations.
    Subsequent call pruning can only remove roots of the type layout. -/
namespace ViveProofs.Packages.Records
open Vive.Core Optimizer
open Diagnostics.Debug.Optimization (optimizer)

def slots (g : Checked) := g.procs.flatMap (·.decl.slots.map (·.ty))

private theorem through (ran : Optimizer.throughCalls g root fresh opts ctx = .ok plan) :
    plan.called.graph.records = g.records := by
  unfold Optimizer.throughCalls at ran
  obtain ⟨ps,_,ran⟩ := Result.bind_ok ran
  let raw := {g with procs := ps}
  let stage := if opts.contexts then ContextCalls.prepare raw root (Optimizer.retainedInputs g) else ⟨raw,{}⟩
  have eq : stage.graph.records = raw.records := by
    unfold stage
    split
    · exact ContextCalls.records ..
    · rfl
  obtain ⟨_,select,ran⟩ := Result.bind_ok ran
  cases Except.ok.inj ran
  exact (Diagnostics.Debug.CallPruning.selected select).records.trans eq

theorem optimized (ok : Optimizer.run g root fresh policy opts ctx = .ok out) :
    out.graph.records = g.records ∧ slots out.graph ⊆ slots g := by
  constructor
  · obtain ⟨⟨_,_⟩,call,fin⟩ := Result.bind_ok ok
    cases fin
    exact through call
  · intro t m
    obtain ⟨q,read,h⟩ := List.mem_flatMap.mp m
    obtain ⟨p,input,decl⟩ := optimizer ok read
    rw [decl] at h
    exact List.mem_flatMap.mpr ⟨p,input,h⟩

end ViveProofs.Packages.Records
