-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Closure
import Vive.Core.CallEffects.Permissions.Proof

/-! Recover the exact effects context, prepared bodies and residual facts
    for a successful requirement inference. -/
namespace Vive.Core.Requirements

open Analysis.Reachable

def workerRestrictions (p : Checked) (instances : List ProcInstance) (seeds : List Fact) : Result (Option CallRestrictions) :=
  if needsWorkers p seeds then some <$> p.callRestrictions instances .concurrent else pure none

private theorem instances_eq {p : Checked} (run : p.callRestrictions instances policy = .ok r) :
    r.instances.map Prod.fst = instances := by
  obtain ⟨_,_,_,_,_,_,decisions,_⟩ := Checked.restrictions_graph run
  unfold CallPolicy.decisions at decisions
  split at decisions
  · rename_i empty
    rw [← Except.ok.inj decisions]
    exact (List.isEmpty_iff.mp empty).symm
  repeat' obtain ⟨_,_,decisions⟩ := Result.bind_ok decisions
  rw [← Except.ok.inj decisions]
  simp [List.map_map, Function.comp_def]

theorem Context.forInference_eq (p : Checked) (instances : List ProcInstance) (seeds : List Fact) :
    Context.forInference p instances seeds = (do
      let faults ← p.callRestrictions instances .noFault
      let workers ← workerRestrictions p instances seeds
      return Context.ofProgram p faults workers) := by
  unfold Context.forInference workerRestrictions
  by_cases needed : needsWorkers p seeds
  · simp only [needed, if_true, Checked.withCallPolicies_eq]
    cases first : p.callRestrictions instances .noFault with
    | error _ => rfl
    | ok f =>
      cases p.callRestrictions instances .concurrent <;>
        simp only [Context.ofProgram, instances_eq first, bind, Except.bind] <;> rfl
  · simp only [needed, Bool.false_eq_true, if_false, pure_bind]

def prep (ctx : Context) := prepare ctx (select ctx.procs ctx.faults)

structure Inference (p : Checked) (instances : List ProcInstance) (seeds : List Fact) (table : Table) where
  faults : CallRestrictions
  workers : Option CallRestrictions
  effects : p.callRestrictions instances .noFault = .ok faults
  restrictions : workerRestrictions p instances seeds = .ok workers
  bodies : List Body
  facts : List Fact
  prepared : p.procs.mapM (prep (Context.ofProgram p faults workers)) = .ok bodies
  found : (Graph.seeded bodies seeds).facts (Context.ofProgram p faults workers) = .ok facts
  reported : Table.ofFacts facts = table

def Inference.ctx (r : Inference p instances seeds table) := Context.ofProgram p r.faults r.workers

def Inference.graph (r : Inference p instances seeds table) := Graph.seeded r.bodies seeds

theorem inference_iff (active : needsInference p) :
    infer p instances seeds = .ok table ↔ Nonempty (Inference p instances seeds table) := by
  simp only [infer,active,if_true,Context.forInference_eq,bind_assoc,pure_bind,Graph.solve]
  constructor
  · intro ok
    obtain ⟨faults,read_,ok⟩ := Result.bind_ok ok
    obtain ⟨workers,prepared,ok⟩ := Result.bind_ok ok
    obtain ⟨nodes,made,ok⟩ := Result.bind_ok ok
    obtain ⟨fs,ran,got⟩ := Result.bind_ok ok
    exact ⟨⟨faults,workers,read_,prepared,nodes,fs,made,ran,Except.ok.inj got⟩⟩
  rintro ⟨⟨faults,workers,first,second,nodes,fs,made,ran,eq⟩⟩
  simp only [prep,Context.ofProgram] at made ran
  simp only [first,second,bind,Except.bind,Context.ofProgram,made,ran,pure,Except.pure,eq]

theorem inferred_empty (off : needsInference p = false) : infer p instances seeds = .ok {} := by
  simp [infer,off,pure,Except.pure]

theorem on_generic {p : Checked} {q : CheckedProc} (used : q ∈ p.procs) (generic : q.decl.params ≠ []) : needsInference p := by
  unfold needsInference
  have yes : p.procs.any (fun q => !q.decl.params.isEmpty) := List.any_eq_true.mpr ⟨q,used,by simp [generic]⟩
  simp [yes]

theorem on_resource {p : Checked} {r : Record} (used : r ∈ p.records) (resource : r.isResource || r.isHostOwned) : needsInference p := by
  unfold needsInference
  have yes : p.records.any (fun r => r.isResource || r.isHostOwned) := List.any_eq_true.mpr ⟨r,used,resource⟩
  simp [yes]

theorem Inference.exact (r : Inference p instances seeds table) :
    r.facts.Nodup ∧ ∀ f, f ∈ r.facts ↔ Reach r.graph.roots (r.graph.consequences r.ctx) f := by
  obtain ⟨once,reach,_⟩ := reachableFromRoots_exact (result_of_scan (Graph.facts_scan _ _ r.found))
  exact ⟨once,reach⟩

theorem Inference.least (r : Inference p instances seeds table) :
    seeds ⊆ r.facts ∧ Closed r.ctx r.bodies r.facts ∧
    ∀ allowed, seeds ⊆ allowed → Closed r.ctx r.bodies allowed → r.facts ⊆ allowed := by
  obtain ⟨valid,best⟩ := Graph.solution r.found
  obtain ⟨seeds_,closed⟩ := generated_iff.mp valid
  exact ⟨seeds_,closed,fun _ included known => best _ (generated_iff.mpr ⟨included,known⟩)⟩

end Vive.Core.Requirements
