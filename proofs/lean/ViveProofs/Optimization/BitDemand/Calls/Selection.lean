-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Calls.Network
import Vive.Core.Optimize.BitDemand.Calls
import ViveProofs.Optimization.BitDemand.Worklist.Report

namespace ViveProofs.Optimization.BitDemand.Calls
open Vive.Core
open Vive.Core.BitDemand.Calls

open Vive.Core.BitDemand (Collected Formals Plans Plan hasWide analyze batch)
open WordFacts.Feedback (Unique identical localPlan)
variable {g : Checked} {q : CheckedProc} {fs : Formals}

theorem wide (names : Unique g) (mem : q ∈ g.procs) :
    (selected g root).wide.contains q.decl.name = hasWide q := by
  apply Bool.eq_iff_iff.mpr
  change q.decl.name ∈ Std.HashSet.ofList _ ↔ _
  rw [member,List.mem_map]
  constructor
  · rintro ⟨p,found,eq⟩
    obtain ⟨live,big⟩ := List.mem_filter.mp found
    exact identical names live mem eq ▸ big
  · exact fun large => ⟨q,List.mem_filter.mpr ⟨mem,large⟩,rfl⟩

private theorem keep {ps : List α} (f : (p : α) → p ∈ ps → β → Id (ForInStep β))
    (get : β → γ) (seed : β) (retains : ∀ p m b, ∃ v, f p m b = .yield v ∧ get v = get b) :
    get (forIn' ps seed f) = get seed := by
  induction ps generalizing seed with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨v,hit,same⟩ := retains p (.head _) seed
    rw [List.forIn'_cons,hit]
    exact (ih _ v (fun x m => retains x (.tail _ m))).trans same

/-- The final pass can only add a plan for an inactive wide worker.
Every ordinary wide worker already belongs to the active component. -/
theorem finalLookup (names : Unique g) (mem : q ∈ g.procs) (live : q.decl.nativeLeaf.isNone)
    (start : Collected g fs) :
    (finish (selected g root) (g.procs.filter hasWide) (fun _ h => (List.mem_filter.mp h).1) start).plans[q.decl.name]? =
      start.plans[q.decl.name]? := by
  unfold finish
  dsimp only
  rw [bind_pure]
  apply keep _ (fun r : Collected g fs => r.plans[q.decl.name]?)
  intro p m s
  dsimp only
  split
  · exact ⟨_,rfl,rfl⟩
  · rename_i missing
    have diff : p.decl.name ≠ q.decl.name := by
      intro same
      obtain ⟨pMem,big⟩ := List.mem_filter.mp m
      cases identical names pMem mem same
      exact missing (usedWide mem big live).2
    exact ⟨_,rfl,by simp [Collected.insert,Std.HashMap.getElem?_insert,diff]⟩

def Independent (g : Checked) (fs : Formals) (plans : Plans) :=
  ∀ p ∈ g.procs, plans.getD p.decl.name {} = analyze p (fs p.decl.name)

private theorem stored (mem : q ∈ g.procs) (big : hasWide q) : (batch (g.procs.filter hasWide) fs).contains q.decl.name := by
  rw [batch,Std.HashMap.contains_ofList,List.contains_iff_mem,List.map_map]
  exact List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨mem,big⟩,rfl⟩

theorem solo (unique : Unique g) : Independent g fs (batch (g.procs.filter hasWide) fs) := by
  intro p mem
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases hit : (batch (g.procs.filter hasWide) fs)[p.decl.name]? with
  | some x => exact localPlan unique mem hit
  | none =>
    have small : ¬hasWide p := fun e => by
      have yes := stored (fs := fs) mem e
      simp [Std.HashMap.contains_eq_isSome_getElem?,hit] at yes
    simp [Worklist.analyze_eq,small]

theorem narrow (empty : (g.procs.filter hasWide).isEmpty) : Independent g fs {} := by
  intro p mem
  have small : ¬hasWide p := fun e => by
    have hit := List.mem_filter.mpr ⟨mem,e⟩
    rw [List.isEmpty_iff.mp empty] at hit
    contradiction
  simp [Worklist.analyze_eq,small]

end ViveProofs.Optimization.BitDemand.Calls
