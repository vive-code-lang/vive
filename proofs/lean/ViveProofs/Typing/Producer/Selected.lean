-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Preparation.Names
import ViveProofs.Typing.Producer.Roots
import ViveProofs.Typing.Producer.LocalContext
import ViveProofs.Typing.Producer.Programs

/-! End-to-end declarative typing of the worker graph chosen for
    a public query or a set of native entries. Each worker is
    checked in the context of its own selected direct callees. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing

/-- A worker retains its actual issuer. Every structurally reachable
    step has the resolver's operand contract, and every step reached by
    the issuer has the complete local operand types. -/
def SelectedOperands (p : Checked) (b : CheckedProc) :=
  ∃ a c t, KeyLower.unhide a = KeyLower.unhide b ∧ Issued a c t ∧
    ∀ plan, let g := env p b.decl plan
    ∀ {pc : Nat} {op y n}, b.code[pc]? = some (.step op y n) →
      (ProcFlow.Visited b.code pc → Check.OperandScope.Resolved g op) ∧
      (Check.Flow.Reaches c pc → HasOperands g op)

theorem WorkerSource.allocated (origin : WorkerSource graph b) : SelectedOperands graph b := by
  obtain ⟨p,a,made,mem,impl,same,_,ctx⟩ := origin
  obtain ⟨c,t,issued_,links⟩ := made a mem impl
  refine ⟨a,c,t,same,issued_,?_⟩
  intro plan g pc op y n hit
  have code := congrArg CheckedProc.code same
  change a.code = b.code at code
  obtain ⟨resolved,types⟩ := issued_.allocated_types (links.operands plan)
  have fetch : a.code[pc]? = some (.step op y n) := code ▸ hit
  refine ⟨fun at_ => ?_,fun reached => ?_⟩
  · exact ((ctx plan).resolved at_ hit).symm ▸ resolved fetch
  have active : ProcFlow.Visited b.code pc := code ▸ links.visited issued_ reached
  exact ((ctx plan).operands active hit).symm ▸ types reached fetch

theorem specialized_allocated (src : Published p) (sel : p.specializeRoots roots = .ok (graph,names))
    (mem : b ∈ graph.procs) (impl : body b) : SelectedOperands graph b := (specialized_source src sel mem impl).allocated

theorem prepared_allocated (src : Vive.Compiler.fromFiles files configure = .ok p)
    (sel : p.prepareRoots root = .ok (graph,names)) (mem : b ∈ graph.procs) (impl : body b) : SelectedOperands graph b := by
  rw [Surface.RootSelection.cached_eq] at sel
  exact specialized_allocated (files_published src) ((Surface.RootSelection.singleton_iff p root).mpr sel) mem impl

theorem WorkerSource.recognized (origin : WorkerSource graph b) (form : Inspectable graph b plan) :
    Recognized (env graph b.decl plan) b := by
  obtain ⟨p,a,made,old,body_,same,portable,both⟩ := origin
  have context := both plan
  have real := context.inspectable same.symm (portable plan) form
  have back := context.symm
  have code := congrArg CheckedProc.code same
  change a.code = b.code at code
  rw [←code] at back
  exact back.recognized same (made.recognized old body_ real)

theorem WorkerSource.instructions (origin : WorkerSource graph b) (form : Inspectable graph b plan) :
    LocallyTyped (env graph b.decl plan) b := (origin.recognized form).locallyTyped

theorem specialized_instructions (src : Published p) (sel : p.specializeRoots roots = .ok (graph,names))
    (mem : b ∈ graph.procs) (impl : body b) (form : Inspectable graph b plan) :
    LocallyTyped (env graph b.decl plan) b := (specialized_source src sel mem impl).instructions form

theorem prepared_instructions (src : Vive.Compiler.fromFiles files configure = .ok p)
    (sel : p.prepareRoots root = .ok (graph,names)) (mem : b ∈ graph.procs) (impl : body b)
    (form : Inspectable graph b plan) : LocallyTyped (env graph b.decl plan) b := by
  rw [Surface.RootSelection.cached_eq] at sel
  exact specialized_instructions (files_published src) ((Surface.RootSelection.singleton_iff p root).mpr sel)
    mem impl form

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

def Selected (p : Checked) :=
  (p.procs.map (·.decl.name)).Nodup ∧ Fragment p

instance : Decidable (Selected p) := by unfold Selected; infer_instance

private theorem ready (fragment : Fragment p) (grants : Capabilities.Source p) (distinct : (p.procs.map (·.decl.name)).Nodup)
    (source : ∀ b ∈ p.procs, body b → WorkerSource p b) (nominal : ViveProofs.Typing.Nominals p.records)
    (mem : q ∈ p.procs) (impl : body q) : ∃ n, Implicit p q.decl.name (CallFrame.infer p) n := by
  apply fragment.1.implicit grants _ (CallFrame.inferred_valid p) nominal distinct ⟨q,findDecl?_named distinct mem,impl⟩
  intro b m h
  exact (source b m h).recognized (fragment.inspectable m h)

/-- The embedded key library supplies the symbol premise uniformly for
    all closed specializations, including native batches. -/
theorem Fragment.selected (f : Fragment graph) (library : Templates.Library) {p : Checked}
    (sel : p.specializeRoots roots = .ok (graph,names)) : Selected graph :=
  ⟨Packages.Preparation.selected_names library sel,f⟩

theorem core_specialized (src : Vive.Core.check input = .ok p)
    (sel : p.specializeRoots roots = .ok (graph,names)) (fragment : Selected graph)
    (mem : q ∈ graph.procs) (impl : body q) : ∃ n, Implicit graph q.decl.name (CallFrame.infer graph) n := by
  have made := check_published src
  have nominal := (admitted_nominal src).perm (specialized_records sel)
  exact ready fragment.2 (specialized_grants (.admitted src) sel) fragment.1
    (fun _ => specialized_source made sel) nominal mem impl

theorem core_prepared (src : Vive.Core.check input = .ok p)
    (sel : p.prepareRoots root = .ok (graph,names)) (fragment : Selected graph)
    (mem : q ∈ graph.procs) (impl : body q) : ∃ n, Implicit graph q.decl.name (CallFrame.infer graph) n := by
  rw [Surface.RootSelection.cached_eq] at sel
  exact core_specialized src ((Surface.RootSelection.singleton_iff p root).mpr sel) fragment mem impl

private theorem input_of_files (src : Vive.Compiler.fromFiles files configure = .ok p) : ∃ input, Vive.Core.check input = .ok p := by
  obtain ⟨_,_,src⟩ := Result.bind_ok src
  obtain ⟨_,_,src⟩ := Result.bind_ok src
  obtain ⟨_,_,src⟩ := Result.bind_ok src
  exact ⟨_,src⟩

theorem specialized_implicit (src : Vive.Compiler.fromFiles files configure = .ok p)
    (sel : p.specializeRoots roots = .ok (graph,names)) (fragment : Selected graph)
    (mem : q ∈ graph.procs) (impl : body q) : ∃ n, Implicit graph q.decl.name (CallFrame.infer graph) n := by
  obtain ⟨_,admit⟩ := input_of_files src
  exact core_specialized admit sel fragment mem impl

theorem prepared_implicit (src : Vive.Compiler.fromFiles files configure = .ok p)
    (sel : p.prepareRoots root = .ok (graph,names)) (fragment : Selected graph)
    (mem : q ∈ graph.procs) (impl : body q) : ∃ n, Implicit graph q.decl.name (CallFrame.infer graph) n := by
  obtain ⟨_,admit⟩ := input_of_files src
  exact core_prepared admit sel fragment mem impl

/-- The compiler's selected entry has both a declarative derivation
    and a successful independent check on the emitted masks. -/
theorem prepared_certified (src : Vive.Compiler.fromFiles files configure = .ok p)
    (sel : p.prepareRoots root = .ok (graph,names)) (fragment : Selected graph)
    (entry_ : graph.findProc? root = some q) (impl : body q) :
    (∃ n, WellTyped graph root n) ∧ (certify graph root).isOk := by
  obtain ⟨member,name⟩ := findDecl?_member entry_
  obtain ⟨n,h⟩ := prepared_implicit src sel fragment member impl
  rw [name] at h
  exact ⟨⟨n,h.typed⟩,certify_iff.mpr ⟨n,h⟩⟩

theorem lowered_implicit (lower : lowerKeys p root = .ok graph) (fragment : Selected graph)
    (member : q ∈ graph.procs) (impl : body q) : ∃ n, Implicit graph q.decl.name (CallFrame.infer graph) n := by
  obtain ⟨_,_,_,_,_,accepted,pruned⟩ := KeyLower.lowerKeys_build lower
  have nominal : ViveProofs.Typing.Nominals graph.records := pruned.1.symm ▸ rechecked_nominal accepted
  exact ready fragment.2 (.pruned accepted pruned) fragment.1
    (fun _ => lowered_source lower) nominal member impl

end ViveProofs.Typing.Producer
