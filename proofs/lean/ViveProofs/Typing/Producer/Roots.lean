-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Reuse

/-! Frame inference and mask fidelity at the public root-selection
    interfaces. The instance table identifies which selection used
    concrete rechecking. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing

theorem specialized_source (src : Published p) (sel : p.specializeRoots roots = .ok (graph,names))
    (mem : b ∈ graph.procs) (impl : body b) (form : FormedBody graph b plan) : WorkerSource graph b := by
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
    rcases KeyLower.lowerInstances_build done with ⟨bad,_⟩ | ⟨_,_,_,built,accepted,pruned⟩
    · contradiction
    exact pruned_source built accepted pruned mem impl form

/-- Successful native specialization of an admitted program yields
    the principal frames and exact masks for each formed worker. -/
theorem specialized_inferred (src : Published p) (sel : p.specializeRoots roots = .ok (graph,names))
    (mem : b ∈ graph.procs) (impl : body b) (form : FormedBody graph b plan) :
    Inferred (env graph b.decl plan) b := (specialized_source src sel mem impl form).inferred form

theorem prepared_inferred (src : Published p) (sel : p.prepareRoots root = .ok (graph,names))
    (mem : b ∈ graph.procs) (impl : body b) (form : FormedBody graph b plan) :
    Inferred (env graph b.decl plan) b := by
  rw [Surface.RootSelection.cached_eq] at sel
  exact specialized_inferred src ((Surface.RootSelection.singleton_iff p root).mpr sel) mem impl form

theorem files_prepared (src : Vive.Compiler.fromFiles files configure = .ok p)
    (sel : p.prepareRoots root = .ok (graph,names)) (mem : b ∈ graph.procs) (impl : body b)
    (form : FormedBody graph b plan) : Inferred (env graph b.decl plan) b :=
  prepared_inferred (files_published src) sel mem impl form

def AllInferred (graph : Checked) (plan : CallFrame.Plan) := ∀ b ∈ graph.procs, body b → Inferred (env graph b.decl plan) b

theorem AllInferred.masks (h : AllInferred p plan) : MaskFidelity p plan := by
  intro q mem impl pc hi need
  obtain ⟨_,_,r⟩ := h _ mem impl
  exact r.faithful hi need

theorem files_prepared_masks (src : Vive.Compiler.fromFiles files configure = .ok p)
    (sel : p.prepareRoots root = .ok (graph,names)) (form : FormedProgram graph plan) : MaskFidelity graph plan := by
  apply AllInferred.masks
  exact fun b mem impl => files_prepared src sel mem impl (form b mem impl)

theorem native_masks (src : Vive.Compiler.fromFiles files configure = .ok p)
    (sel : p.specializeRoots roots = .ok (graph,names)) (form : FormedProgram graph plan) : MaskFidelity graph plan := by
  apply AllInferred.masks
  exact fun b mem impl => specialized_inferred (files_published src) sel mem impl (form b mem impl)

theorem specialized_frames (src : Published p) (sel : p.specializeRoots roots = .ok (graph,names))
    (mem : b ∈ graph.procs) (impl : body b) (form : FormedBody graph b plan) :
    SelectedFrames (env graph b.decl plan) b := (specialized_source src sel mem impl form).frames form

theorem files_prepared_frames (src : Vive.Compiler.fromFiles files configure = .ok p)
    (sel : p.prepareRoots root = .ok (graph,names)) (mem : b ∈ graph.procs) (impl : body b)
    (form : FormedBody graph b plan) : SelectedFrames (env graph b.decl plan) b := by
  rw [Surface.RootSelection.cached_eq] at sel
  exact specialized_frames (files_published src) ((Surface.RootSelection.singleton_iff p root).mpr sel) mem impl form

end ViveProofs.Typing.Producer
