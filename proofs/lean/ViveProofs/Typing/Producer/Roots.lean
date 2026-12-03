-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Reuse

/-! Frame inference and mask fidelity at the public root-selection
    interfaces. The instance table identifies which selection used
    concrete rechecking. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing
open Packages.Instances (concrete)

private theorem named {entry : String} {p : Checked} (hit : p.instancesFrom ((entry::rest).map concrete) = .ok all)
    (lower : KeyLower.lowerInstances p entry all false rest = .ok (graph,names)) : names ≠ [] := by
  have h := Packages.Instances.covers hit
  have there := h.roots (concrete entry) (by simp)
  obtain ⟨order,_⟩ := Packages.Instances.lowered_inventory lower (Packages.Instances.instances_exact hit).1
    fun n m => h.roots (concrete n) (List.mem_map.mpr ⟨n,List.mem_cons_of_mem _ m,rfl⟩)
  intro bad
  simp only [bad,List.map_nil] at order
  rw [←order] at there
  contradiction

def AvailableScope (p : Checked) (names : List (ProcInstance × String)) (b : CheckedProc) :=
  names.isEmpty = false → LinkedAt p Ordinary b

instance : Decidable (AvailableScope p names b) := by unfold AvailableScope; infer_instance

/-- The syntactic requirements for a worker. Reused bodies require
    only formation. On a pruned recheck the caller and its direct
    targets use their ordinary declaration scopes. -/
def Worker (p : Checked) (names : List (ProcInstance × String)) (b : CheckedProc) :=
  FormedBody p b ∧ AvailableScope p names b

instance : Decidable (Worker p names b) := by unfold Worker; infer_instance

theorem specialized_source (src : Published p) (sel : p.specializeRoots roots = .ok (graph,names))
    (mem : b ∈ graph.procs) (impl : body b) (scope : AvailableScope graph names b) : WorkerSource graph b := by
  have inventory := Packages.Instances.native sel
  cases roots with
  | nil => cases sel; contradiction
  | cons entry rest =>
    obtain ⟨_,_,sel⟩ := Result.bind_ok sel
    obtain ⟨all,hit,sel⟩ := Result.bind_ok sel
    obtain ⟨maybe,used,done⟩ := Result.bind_ok sel
    cases maybe
    case some g =>
      cases done
      exact reused_source src used inventory.workers mem impl
    have needed := named hit done
    have ready := scope (List.isEmpty_eq_false_iff.mpr needed)
    rcases KeyLower.lowerInstances_build done with ⟨bad,_⟩ | ⟨_,_,_,_,accepted,pruned⟩
    · contradiction
    exact pruned_source accepted pruned mem impl ready

/-- Successful native specialization of an admitted program yields
    the principal frames and exact masks for each formed worker. -/
theorem specialized_inferred (src : Published p) (sel : p.specializeRoots roots = .ok (graph,names))
    (mem : b ∈ graph.procs) (impl : body b) (form : Worker graph names b) :
    Inferred (env graph b.decl plan) b := (specialized_source src sel mem impl form.2).inferred form.1

theorem prepared_inferred (src : Published p) (sel : p.prepareRoots root = .ok (graph,names))
    (mem : b ∈ graph.procs) (impl : body b) (form : Worker graph names b) :
    Inferred (env graph b.decl plan) b := by
  rw [Surface.RootSelection.cached_eq] at sel
  exact specialized_inferred src ((Surface.RootSelection.singleton_iff p root).mpr sel) mem impl form

theorem files_prepared (src : Vive.Compiler.fromFiles files configure = .ok p)
    (sel : p.prepareRoots root = .ok (graph,names)) (mem : b ∈ graph.procs) (impl : body b)
    (form : Worker graph names b) : Inferred (env graph b.decl plan) b :=
  prepared_inferred (files_published src) sel mem impl form

def Workers (graph : Checked) (names : List (ProcInstance × String)) := ∀ b ∈ graph.procs, body b → Worker graph names b

instance : Decidable (Workers p names) := by unfold Workers; infer_instance

def AllInferred (graph : Checked) (plan : CallFrame.Plan) := ∀ b ∈ graph.procs, body b → Inferred (env graph b.decl plan) b

theorem AllInferred.masks (h : AllInferred p plan) : MaskFidelity p plan := by
  intro q mem impl pc hi need
  obtain ⟨_,_,r⟩ := h _ mem impl
  exact r.faithful hi need

theorem files_prepared_masks (src : Vive.Compiler.fromFiles files configure = .ok p)
    (sel : p.prepareRoots root = .ok (graph,names)) (form : Workers graph names) : MaskFidelity graph plan := by
  apply AllInferred.masks
  exact fun b mem impl => files_prepared src sel mem impl (form b mem impl)

theorem native_masks (src : Vive.Compiler.fromFiles files configure = .ok p)
    (sel : p.specializeRoots roots = .ok (graph,names)) (form : Workers graph names) : MaskFidelity graph plan := by
  apply AllInferred.masks
  exact fun b mem impl => specialized_inferred (files_published src) sel mem impl (form b mem impl)

theorem specialized_frames (src : Published p) (sel : p.specializeRoots roots = .ok (graph,names))
    (mem : b ∈ graph.procs) (impl : body b) (form : Worker graph names b) :
    SelectedFrames (env graph b.decl plan) b := (specialized_source src sel mem impl form.2).frames form.1

theorem files_prepared_frames (src : Vive.Compiler.fromFiles files configure = .ok p)
    (sel : p.prepareRoots root = .ok (graph,names)) (mem : b ∈ graph.procs) (impl : body b)
    (form : Worker graph names b) : SelectedFrames (env graph b.decl plan) b := by
  rw [Surface.RootSelection.cached_eq] at sel
  exact specialized_frames (files_published src) ((Surface.RootSelection.singleton_iff p root).mpr sel) mem impl form

end ViveProofs.Typing.Producer
