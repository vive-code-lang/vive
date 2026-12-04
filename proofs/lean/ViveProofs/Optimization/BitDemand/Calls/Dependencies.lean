-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Calls.Network
import ViveProofs.Optimization.BitDemand.Worklist.Report
import Vive.Core.Optimize.BitDemand.Calls.Rounds

namespace ViveProofs.Optimization.BitDemand.Calls
open Vive.Core
open Vive.Core.BitDemand.Calls

open Vive.Core.BitDemand (Inputs Demand Exits observe)
open SSA.WordFacts (contextOf)

def SameInputs (p : CheckedProc) (a b : Inputs) := ∀ name, Client p name → a[name]? = b[name]?

private theorem sources (a b : Inputs) (op : Operation SSA.Binding SSA.Word)
    (same : ∀ name args, op = .call name [] args [] → a[name]? = b[name]?) :
    Worklist.roots p a op = Worklist.roots p b op := by
  fun_cases Worklist.roots p a op <;> simp_all [Worklist.roots]

private theorem lookup {a b : Inputs} (same : a[name]? = b[name]?) : a.contains name = b.contains name := by
  simp [Std.HashMap.contains_eq_isSome_getElem?,same]

private theorem contents (same : SameInputs p a b) (site : SSA.Site) (mem : site ∈ p.graph.sites) :
    Worklist.initial p a exits site = Worklist.initial p b exits site ∧ Worklist.proposal a d site = Worklist.proposal b d site := by
  constructor
  · unfold Worklist.initial
    cases at_ : site.instruction with
    | step op i j => exact sources _ _ _ (fun name args eq => same _ ⟨site,mem,args,i,j,eq ▸ at_⟩)
    | _ => rfl
  · unfold Worklist.proposal
    split
    · rename_i name args i j call
      rw [lookup (same _ ⟨site,mem,args,i,j,call⟩)]
    · rfl

private theorem collect (xs : List SSA.Site) (same : SameInputs p a b) (mem : xs ⊆ p.graph.sites.toList) :
    xs.flatMap (Worklist.initial p a exits) = xs.flatMap (Worklist.initial p b exits) ∧
      xs.filterMap (Worklist.proposal a d) = xs.filterMap (Worklist.proposal b d) := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨l,r⟩ := contents (exits := exits) (d := d) same x (Array.mem_toList.mp (mem (.head _)))
    obtain ⟨left,right⟩ := ih (fun _ h => mem (.tail _ h))
    simp [List.filterMap_cons,l,r,left,right]

theorem SameInputs.answer (same : SameInputs p a b) (fs : Array (Option UInt64)) (exits : Exits) :
    Worklist.answer (contextOf p fs) a exits = Worklist.answer (contextOf p fs) b exits := by
  have eq := (collect (d := ({} : Demand)) (exits := exits) _ same (fun _ h => h)).1
  have seed : Vive.Core.BitDemand.seed p a exits = Vive.Core.BitDemand.seed p b exits := by
    simp only [Worklist.seed_eq,Worklist.seeds,eq]
  unfold Worklist.answer Vive.Core.BitDemand.solve
  change Vive.Core.BitDemand.drain _ (Vive.Core.BitDemand.seed p a exits) _ = _
  rw [seed]; rfl

/-- The local analysis reads an interprocedural input policy only
for direct callees named by its own SSA sites. -/
theorem SameInputs.observe (same : SameInputs p a b) (fs : Array (Option UInt64)) (exits : Exits) (wide : Bool) :
    observe p fs a exits wide = observe p fs b exits wide := by
  rw [Worklist.observe_eq,Worklist.observe_eq,same.answer]
  unfold Worklist.report
  have eq := (collect (d := (Worklist.answer (contextOf p fs) b exits).1) (exits := exits) _ same (fun _ h => h)).2
  change (contextOf p fs).p.graph.sites.toList.filterMap _ = _ at eq
  rw [eq]; rfl

theorem response {net : Network g} {a b : Round g fs} (same : SameInputs (proc net n) a.inputs b.inputs) (ready : a.outputs.get! n = b.outputs.get! n) :
    report net a n = report net b n := by
  unfold report
  rw [ready]
  exact same.observe _ _ _

theorem destination (at_ : msg ∈ (report net state name).calls) : state.inputs.contains msg.callee := by
  have mem := Array.mem_toList.mpr at_
  simp only [report,Worklist.observe_eq,Worklist.report,List.toList_toArray] at mem
  obtain ⟨site,_,eq⟩ := List.mem_filterMap.mp mem
  unfold Worklist.proposal at eq
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  cases Option.some.inj eq
  assumption

end ViveProofs.Optimization.BitDemand.Calls
