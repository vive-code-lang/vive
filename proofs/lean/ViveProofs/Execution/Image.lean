-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Code
import ViveProofs.Packages.Inventory
import ViveProofs.HostEntry.Source
import ViveProofs.HostEntry.Stores

/-! Recover the ordinary machine's instruction-set obligations from
    a source graph retained by the production root selector. -/
namespace ViveProofs.Execution
open Vive.Core Reference

structure Image (g : Checked) : Prop where
  code : Typed.Lowered g
  records : RecordForms g.records
  literals : ByteLiterals.Interned g

theorem Image.reused (source : check program = .ok p) (forms : RecordForms p.records)
    (selected : Checked.reachableNamed p root = .ok (graph, [])) : Image graph := by
  obtain ⟨_, _, reuse⟩ := Packages.Instances.reused_entry selected
  obtain ⟨same, _, _⟩ := KeyLower.sourceGraph_workers reuse
  exact ⟨.reuse (.checked source) reuse, same.symm ▸ forms, Checked.reachableNamed_interned (check_interned source) selected⟩

theorem Image.files {files : Vive.Source.Files} (source : Vive.Compiler.fromFiles files = .ok p)
    (selected : p.prepareRoots root = .ok (graph, [])) : Image graph := by
  rw [Surface.RootSelection.cached_eq] at selected
  have forms := Vive.Compiler.file_forms source
  obtain ⟨_, _, done⟩ := Result.bind_ok source
  obtain ⟨_, _, done⟩ := Result.bind_ok done
  exact .reused done forms selected

theorem Image.decline (h : Image p) (typed : Typing.WellTyped p.declineAssembly root n) : Image p.declineAssembly :=
  ⟨h.code.decline typed, h.records, h.literals.decline⟩

/-- On a graph retained from source, the typing and the selection
    justify each typed activation on the actual prefix. Providers
    supply their own typed results and preserve borrowed regions. -/
theorem Image.prefix_ (h : Image g) (typed : Typing.WellTyped g root n) (tags : Typed.WordTags g.records)
    (admit : policy.admitParallel) (found : g.findProc? root = some q) (supplied : Typed.Supplies g m oracle)
    (inputs : HostEntry.Initial g q.decl xs args m) (run : Provider.Prefix g policy oracle q args m state f ks final next) :
    ∃ r, Typed.Later (HostEntry.context (HostEntry.table g xs)) r ∧ Typed.Stores r g m final ∧
      ∃ start, @Typed.Active r g root n policy f.proc start f.pc f.slots :=
  Typed.prefix_stores typed (h.code.dispatch typed admit) (h.code.mono.instantiated typed) h.records tags supplied
    (inputs.stores h.literals) found (inputs.inputs (HostEntry.host_products h.records) typed found) run

theorem Image.callable (h : Image g) (typed : Typing.WellTyped g root n) (tags : Typed.WordTags g.records)
    (admit : policy.admitParallel) (ordinary : Typed.Unscheduled g) (local_ : Typed.LocalCalls g root n)
    (found : g.findProc? root = some q) (inputs : HostEntry.Initial g q.decl xs args m) :
    Typed.Outcome g.records q.decl (Scheduler.callable g q args policy fuel m) := by
  have result := Typed.execution_stores (fuel := fuel) typed (h.code.dispatch typed admit) (h.code.mono.instantiated typed)
    h.records tags (h.code.keys.sequential ordinary typed) local_ (inputs.stores h.literals)
    found (inputs.inputs (HostEntry.host_products h.records) typed found)
  unfold Typed.Unscheduled at ordinary
  simpa only [Scheduler.callable, ordinary, Bool.false_eq_true, ↓reduceIte, bind_pure] using result

end ViveProofs.Execution
