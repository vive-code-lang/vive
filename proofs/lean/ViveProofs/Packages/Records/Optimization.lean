-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Debug.Optimization

/-! Worker cloning preserves formal and local slot declarations.
    Subsequent call pruning can only remove roots of the type layout. -/
namespace ViveProofs.Packages.Records
open Vive.Core Optimizer
open Diagnostics.Debug.Optimization (optimizer)

def slots (g : Checked) := g.procs.flatMap (·.decl.slots.map (·.ty))

private theorem reachable (ok : Calls.reachable g root = .ok out) : out.records = g.records := by
  unfold Calls.reachable at ok
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  cases Except.ok.inj ok
  rfl

private theorem sweep (done : Calls.sweep root fresh g fuel = .ok plan) : plan.graph.records = g.records := by
  induction fuel generalizing g with
  | zero =>
    rw [Calls.sweep] at done <;> try simp
    cases done; rfl
  | succ n ih =>
    rw [Calls.sweep] at done
    obtain ⟨⟨changed,rows⟩,_,done⟩ := Result.bind_ok done
    dsimp only at done
    split at done
    · obtain ⟨_,reduces,done⟩ := Result.bind_ok done
      simp only [bind_pure] at done
      have same := reachable reduces
      exact (ih done).trans same
    · cases done; rfl

private theorem calls (done : Optimizer.calls g root fresh = .ok plan) : plan.graph.records = g.records := by
  obtain ⟨_,reduces,loop⟩ := Result.bind_ok done
  exact (sweep loop).trans (reachable reduces)

private theorem branch {g : Checked} {test : Prop} [Decidable test] {rest : ContextCalls.Plan}
    (kept : rest.graph.records = g.records) :
    (if test then (⟨g,{}⟩ : ContextCalls.Plan) else rest).graph.records = g.records := by
  split
  · rfl
  · exact kept

private theorem contexts : (ContextCalls.prepare g root inputs).graph.records = g.records := by
  unfold ContextCalls.prepare
  apply branch
  apply branch
  rfl

private theorem through (ran : Optimizer.throughCalls g root fresh opts ctx = .ok plan) :
    plan.called.graph.records = g.records := by
  unfold Optimizer.throughCalls at ran
  obtain ⟨ps,_,ran⟩ := Result.bind_ok ran
  let raw := {g with procs := ps}
  let stage := if opts.contexts then ContextCalls.prepare raw root (Optimizer.retainedInputs g) else ⟨raw,{}⟩
  have eq : stage.graph.records = raw.records := by
    unfold stage
    split
    · exact contexts
    · rfl
  obtain ⟨_,select,ran⟩ := Result.bind_ok ran
  cases Except.ok.inj ran
  exact (calls select).trans eq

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
