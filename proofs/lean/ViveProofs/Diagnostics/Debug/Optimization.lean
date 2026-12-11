-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Debug.CallPruning
import ViveProofs.Packages.Enumeration
import Vive.Core.Native.BoundsProof

/-! VC-018. Context specialization may allocate new worker symbols.
    All the other declaration fields on any worker selected by native
    lowering are exactly those of one input declaration. -/
namespace ViveProofs.Diagnostics.Debug.Optimization
open Vive.Core Native
open ContextCalls (HasSource Indexed)

private theorem declaration (h : Indexed g q) : HasSource g q := by
  obtain ⟨p,mem,used,_⟩ := h
  exact ⟨p,mem,used⟩

theorem through_origin (ran : Optimizer.throughCalls g root fresh opts ctx = .ok plan)
    (member : q ∈ plan.called.graph.procs) : ContextCalls.Traced g q := by
  unfold Optimizer.throughCalls at ran
  obtain ⟨procs,rewritten,ran⟩ := Result.bind_ok ran
  let base := {g with procs}
  let specialize := if opts.contexts then ContextCalls.prepare base root (Optimizer.retainedInputs g)
    else ⟨base,{}⟩
  obtain ⟨final,trim,ran⟩ := Result.bind_ok ran
  change Optimizer.calls specialize.graph root fresh = .ok final at trim
  cases Except.ok.inj ran
  obtain ⟨s,cloned,update⟩ := (CallPruning.selected trim).workers.member member
  have has : ContextCalls.Traced base s := by
    unfold specialize at cloned
    split at cloned
    · exact ContextCalls.traced cloned
    · exact ⟨s,cloned,rfl,.refl _,.self⟩
  obtain ⟨t,taken,decl,pc,src⟩ := has
  obtain ⟨p,original,edited⟩ := (Packages.mapM_iff rewritten).mp taken
  exact ⟨p,original,by rw [update.decl,decl,Rewrite.declaration edited],
    ((Edits.rewrite edited).trans pc).trans update.sites,((Rewrite.Preserves.rewrite edited).graph.trans src).trans update.graph⟩

theorem indices (ran : Optimizer.throughCalls g root fresh opts ctx = .ok plan)
    (member : q ∈ plan.called.graph.procs) : Indexed g q := (through_origin ran member).indexed

theorem throughCalls (ran : Optimizer.throughCalls g root fresh opts ctx = .ok plan)
    (member : q ∈ plan.called.graph.procs) : HasSource g q := declaration (indices ran member)

theorem traced (ran : Optimizer.run g root fresh policy opts ctx = .ok out)
    (member : q ∈ out.graph.procs) : ContextCalls.Traced g q := by
  obtain ⟨⟨_,_⟩,call,fin⟩ := Result.bind_ok ran
  cases fin
  exact through_origin call member

theorem optimized (ran : Optimizer.run g root fresh policy opts ctx = .ok out)
    (member : q ∈ out.graph.procs) : Indexed g q := (traced ran member).indexed

theorem optimizer (ran : Optimizer.run g root fresh policy opts ctx = .ok out)
    (member : q ∈ out.graph.procs) : HasSource g q := declaration (optimized ran member)

theorem selected {l : Lowering} (prov : Bounds.Provenance l root ctx)
    (chosen : w ∈ (l.planWorkers read_ prepared).workers) : w.proc ∈ l.graph.procs := by
  obtain ⟨out,mem,rfl⟩ := List.mem_map.mp chosen
  obtain ⟨frame,base,same⟩ := Optimizer.Workers.select_member mem
  change out.toProcedure.proc ∈ l.graph.procs
  rw [same]
  exact (CallBounds.planned (prov.routed _ base).1).1

/-- Each worker in the plan chosen for C emission has an input
    declaration. In particular its lexically visible name, definition
    location and every body row are preserved even for context clones. -/
theorem indexed
    (made : Lowering.prepare g root stem watch fresh boundary layout inputs policy opts separate imports abi = .ok l)
    (chosen : w ∈ (l.planWorkers read_ prepared).workers) : Indexed g w.proc := by
  obtain ⟨pr,ran,eq,prov⟩ := Bounds.prepared_program made
  have here := selected prov chosen
  rw [eq] at here
  exact optimized ran here

theorem source
    (made : Lowering.prepare g root stem watch fresh boundary layout inputs policy opts separate imports abi = .ok l)
    (chosen : w ∈ (l.planWorkers read_ prepared).workers) : HasSource g w.proc := declaration (indexed made chosen)

theorem debugInfo
    (made : Lowering.prepare g root stem watch fresh boundary layout inputs policy opts separate imports abi = .ok l)
    (enabled : opts.debugInfo = some info) : l.debugInfo = some info := by
  suffices kept : Result.Ensures (fun l : Lowering => l.debugInfo = some info)
      (Lowering.prepare g root stem watch fresh boundary layout inputs policy opts separate imports abi) by
    unfold Result.Ensures at kept
    exact kept l made
  unfold Lowering.prepare
  repeat' first
    | intro _
    | simp only [Result.ensures_bind,Result.ensures_pure,enabled]
    | split
    | rfl

end ViveProofs.Diagnostics.Debug.Optimization
