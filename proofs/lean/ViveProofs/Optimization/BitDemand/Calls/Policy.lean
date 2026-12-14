-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Calls.Program

namespace ViveProofs.Optimization.BitDemand.Calls
open Vive.Core
open Vive.Core.BitDemand.Calls

open Vive.Core.BitDemand (Inputs Exits Formals Plans Observation hasWide inputBits outputBits proposal)
open SSA.WordFacts (contextOf)

structure Policy where
  inputs : Inputs
  exits : String → Exits

def Policy.entry (p : Policy) (n : String) (i : Nat) := (p.inputs[n]?).elim all (·[i]!)

def Policy.result (p : Policy) (fs : Formals) (q : CheckedProc) :=
  Worklist.answer (contextOf q (fs q.decl.name)) p.inputs (p.exits q.decl.name)

def Policy.output (p : Policy) (fs : Formals) (q : CheckedProc) :=
  Vive.Core.BitDemand.observe q (fs q.decl.name) p.inputs (p.exits q.decl.name) (hasWide q)

def Policy.full : Policy := ⟨{},fun _ _ _ => all⟩
def Policy.shared (s : Round g fs) : Policy := ⟨s.inputs,fun n =>
  if s.inputs.contains n then (s.outputs.get! n).mask else fun _ _ => all⟩

def Worker (g : Checked) (p : CheckedProc) := p ∈ g.procs ∧ p.decl.nativeLeaf.isNone

def Calling (p : CheckedProc) (n : String) (args : List SSA.Binding) :=
  ∃ site ∈ p.graph.sites, ∃ i j, site.instruction = .step (.call n [] args []) i j

theorem Calling.client (h : Calling p k args) : Client p k := by
  obtain ⟨site,mem,i,j,eq⟩ := h
  exact ⟨site,mem,args,i,j,eq⟩

/-- One policy accounts for every ordinary worker in the selected
graph. The public exits preserve all bits. Each caller's requested
output bits fit the corresponding callee exit, and the callee's
actual entry requirements fit the policy seen by its callers. -/
structure Governed (g : Checked) (root : String) (fs : Formals) (plans : Plans) (policy : Policy) : Prop where
  plans : ∀ q, Worker g q → plans.getD q.decl.name {} = (policy.output fs q).plan
  width : ∀ q, Worker g q → ∀ ms, policy.inputs[q.decl.name]? = some ms → ms.size = q.decl.args.length
  exposed : ∀ q, Worker g q → external (selected g root) q.decl.name →
    ∀ ok i, i < q.decl.args.length → policy.exits q.decl.name ok i = all
  arguments : ∀ q, Worker g q → ∀ i a, q.decl.args[i]? = some a →
    Within (inputBits q (policy.result fs q).1 i a) (policy.entry q.decl.name i)
  requests : ∀ p q, Worker g p → Worker g q → ∀ args, Calling p q.decl.name args →
    ∀ ok i b, i < q.decl.args.length → args[i]? = some b →
    Within (outputBits (policy.result fs p).1 ok b) (policy.exits q.decl.name ok i)

theorem Independent.full (h : Independent g fs plans) : Governed g root fs plans .full := by
  constructor
  · intro q mem
    rw [h q mem.1,Policy.output,Worklist.observation,Worklist.analyze_eq]
    rfl
  · simp [Policy.full]
  · intros; rfl
  · intro q mem i a hit
    simp [Policy.entry,Policy.full,Within.total]
  · intros; exact Within.total

theorem Policy.required (policy : Policy) (fs : Formals) (q : CheckedProc) (formal : q.decl.args[i]? = some a) :
    (policy.output fs q).arguments[i]! = inputBits q (policy.result fs q).1 i a := by
  rw [Policy.output,Worklist.observe_eq]
  obtain ⟨valid,eq⟩ := List.getElem?_eq_some_iff.mp formal
  simp [Worklist.report,contextOf,Policy.result,getElem!_def,valid,eq]

theorem Policy.reported (policy : Policy) (fs : Formals) (source_ : Calling p name args) (seen : policy.inputs.contains name) :
    Vive.Core.BitDemand.output (policy.result fs p).1 name args ∈ (policy.output fs p).calls := by
  obtain ⟨site,mem,i,j,call⟩ := source_
  rw [Policy.output,Worklist.observe_eq]
  apply Array.mem_toList.mp
  simp only [Worklist.report,List.toList_toArray]
  apply List.mem_filterMap.mpr
  refine ⟨site,Array.mem_toList.mpr mem,?_⟩
  simp [proposal,Policy.result,call,seen]

theorem sent {i : Nat} (hit : args[i]? = some b) :
    (requested (Vive.Core.BitDemand.output d name args) ok)[i]! = outputBits d ok b := by
  cases ok <;> simp [requested,Vive.Core.BitDemand.output,getElem!_def,hit]

end ViveProofs.Optimization.BitDemand.Calls
