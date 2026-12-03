-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Roots
import ViveProofs.Typing.Producer.LocalContext
import ViveProofs.Typing.Producer.Programs

/-! End-to-end declarative typing of the worker graph chosen for
    a public query or a set of native entries. Each worker is
    checked in the context of its own selected direct callees. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing

theorem WorkerSource.recognized (origin : WorkerSource graph b) (form : Inspectable graph b plan) :
    Recognized (env graph b.decl plan) b := by
  obtain ⟨p,a,made,old,body_,same,both⟩ := origin
  have context := both plan
  have real := context.inspectable same.symm form
  have back := context.symm
  have code := congrArg CheckedProc.code same
  change a.code = b.code at code
  rw [←code] at back
  exact back.recognized same (made.recognized old body_ real)

theorem WorkerSource.instructions (origin : WorkerSource graph b) (form : Inspectable graph b plan) :
    LocallyTyped (env graph b.decl plan) b := (origin.recognized form).locallyTyped

theorem specialized_instructions (src : Published p) (sel : p.specializeRoots roots = .ok (graph,names))
    (mem : b ∈ graph.procs) (impl : body b) (scope : AvailableScope graph names b) (form : Inspectable graph b plan) :
    LocallyTyped (env graph b.decl plan) b := (specialized_source src sel mem impl scope).instructions form

theorem prepared_instructions (src : Vive.Compiler.fromFiles files = .ok p)
    (sel : p.prepareRoots root = .ok (graph,names)) (mem : b ∈ graph.procs) (impl : body b)
    (scope : AvailableScope graph names b) (form : Inspectable graph b plan) : LocallyTyped (env graph b.decl plan) b := by
  rw [Surface.RootSelection.cached_eq] at sel
  exact specialized_instructions (files_published src) ((Surface.RootSelection.singleton_iff p root).mpr sel)
    mem impl scope form

theorem prepared_grants (src : Vive.Compiler.fromFiles files configure = .ok p)
    (sel : p.prepareRoots root = .ok (graph,names)) : Capabilities.Source graph := by
  rw [Surface.RootSelection.cached_eq] at sel
  exact specialized_grants (files_grants src) ((Surface.RootSelection.singleton_iff p root).mpr sel)

theorem specialized_records {p : Checked} (sel : p.specializeRoots roots = .ok (graph,names)) :
    graph.records.Perm p.records := by
  cases roots
  · cases sel; rfl
  obtain ⟨_,_,sel⟩ := Result.bind_ok sel
  obtain ⟨_,_,sel⟩ := Result.bind_ok sel
  obtain ⟨_,used,done⟩ := Result.bind_ok sel
  split at done
  · cases done
    rw [(KeyLower.sourceGraph_workers used).1]
  exact KeyLower.lowerInstances_records done

def Selected (p : Checked) (names : List (ProcInstance × String)) :=
  (p.procs.map (·.decl.name)).Nodup ∧ Fragment p ∧ ∀ b ∈ p.procs, body b → AvailableScope p names b

instance : Decidable (Selected p names) := by unfold Selected; infer_instance

private theorem ready (fragment : Fragment p) (grants : Capabilities.Source p) (distinct : (p.procs.map (·.decl.name)).Nodup)
    (source : ∀ b ∈ p.procs, body b → WorkerSource p b) (nominal : ViveProofs.Typing.Nominals p.records)
    (mem : q ∈ p.procs) (impl : body q) : ∃ n, Implicit p q.decl.name (CallFrame.infer p) n := by
  apply fragment.1.implicit grants _ (CallFrame.inferred_valid p) nominal distinct ⟨q,findDecl?_named distinct mem,impl⟩
  intro b m h
  exact (source b m h).recognized (fragment.2 b m h)

theorem specialized_implicit (src : Vive.Compiler.fromFiles files = .ok p)
    (sel : p.specializeRoots roots = .ok (graph,names)) (fragment : Selected graph names)
    (mem : q ∈ graph.procs) (impl : body q) : ∃ n, Implicit graph q.decl.name (CallFrame.infer graph) n := by
  have made := files_published src
  have nominal := (files_nominal src).perm (specialized_records sel)
  exact ready fragment.2.1 (specialized_grants (files_grants src) sel) fragment.1
    (fun b m h => specialized_source made sel m h (fragment.2.2 b m h)) nominal mem impl

theorem prepared_implicit (src : Vive.Compiler.fromFiles files = .ok p)
    (sel : p.prepareRoots root = .ok (graph,names)) (fragment : Selected graph names)
    (mem : q ∈ graph.procs) (impl : body q) : ∃ n, Implicit graph q.decl.name (CallFrame.infer graph) n := by
  rw [Surface.RootSelection.cached_eq] at sel
  exact specialized_implicit src ((Surface.RootSelection.singleton_iff p root).mpr sel) fragment mem impl

/-- The compiler's selected entry has both a declarative derivation
    and a successful independent check on the emitted masks. -/
theorem prepared_certified (src : Vive.Compiler.fromFiles files = .ok p)
    (sel : p.prepareRoots root = .ok (graph,names)) (fragment : Selected graph names)
    (entry_ : graph.findProc? root = some q) (impl : body q) :
    (∃ n, WellTyped graph root n) ∧ (certify graph root).isOk := by
  obtain ⟨member,name⟩ := findDecl?_member entry_
  obtain ⟨n,h⟩ := prepared_implicit src sel fragment member impl
  rw [name] at h
  exact ⟨⟨n,h.typed⟩,certify_iff.mpr ⟨n,h⟩⟩

def Rechecked (p : Checked) :=
  (p.procs.map (·.decl.name)).Nodup ∧ Fragment p ∧ ∀ b ∈ p.procs, body b → LinkedAt p Ordinary b

instance : Decidable (Rechecked p) := by unfold Rechecked; infer_instance

theorem lowered_implicit (src : Vive.Compiler.fromFiles files = .ok p)
    (lower : lowerKeys p root = .ok graph) (fragment : Rechecked graph)
    (member : q ∈ graph.procs) (impl : body q) : ∃ n, Implicit graph q.decl.name (CallFrame.infer graph) n := by
  have nominal := (files_nominal src).lowered lower
  obtain ⟨_,_,_,_,_,accepted,pruned⟩ := KeyLower.lowerKeys_build lower
  exact ready fragment.2.1 (.pruned accepted pruned) fragment.1
    (fun b m h => pruned_source accepted pruned m h (fragment.2.2 b m h)) nominal member impl

end ViveProofs.Typing.Producer
