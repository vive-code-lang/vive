-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Executability
import Vive.Core.Reference.Scheduler
import Vive.Core.Reference.Typing.Loans.World
import ViveProofs.Packages.Inventory
import ViveProofs.HostEntry.Source
import ViveProofs.HostEntry.Stores
import ViveProofs.Surface.Frontend

/-! Recover the ordinary machine's instruction-set obligations from
    the graph retained by the production selector or its validated
    alignment with the specialized source. -/
namespace ViveProofs.Execution
open Vive.Core Reference Vive.Compiler.Correspondence

inductive SelectionCode (g : Checked) (root : String) : Prop
  | direct (mono : Typed.Monomorphic g) (clean : Typed.NoKeys g)
  | aligned (pair : Alignment.Certificate g meaning root) (known : Selection.ResolvedProgram meaning)

theorem SelectionCode.executable (code : SelectionCode g root) (typed : Typing.WellTyped g root n) :
    Selection.Executable g root n := by
  cases code with
  | direct mono clean => exact Selection.Executable.direct mono clean typed
  | aligned pair known => exact Selection.Executable.aligned pair known typed

theorem SelectionCode.decline (code : SelectionCode g root) : SelectionCode g.declineAssembly root := by
  cases code with
  | direct mono clean => exact .direct mono.decline clean.decline
  | aligned pair known => exact .aligned pair.decline known.decline

theorem SelectionCode.validated (v : Selection.Validation src linked g names root)
    (helpers : Selection.ResolvedProgram v.keys.library) : SelectionCode g root :=
  .aligned v.backward (fun _ member => v.instructions helpers member)

structure Image (g : Checked) (root : String) : Prop where
  code : SelectionCode g root
  methods : Typed.MethodArity g
  records : RecordForms g.records
  literals : ByteLiterals.Interned g

private theorem selected (source : check program = .ok p) (forms : RecordForms p.records)
    (made : Checked.reachableNamed p root = .ok (graph, names)) (code : SelectionCode graph root) :
    Image graph root :=
  ⟨code, (Typed.MethodArity.checked source).selected made, forms.perm (Checked.reachableNamed_records made),
    Checked.reachableNamed_interned (check_interned source) made⟩

theorem Image.reused (source : check program = .ok p) (forms : RecordForms p.records)
    (made : Checked.reachableNamed p root = .ok (graph, [])) : Image graph root := by
  obtain ⟨_, _, reuse⟩ := Packages.Instances.reused_entry made
  obtain ⟨mono, _, clean⟩ := Typed.Lowered.reuse (.checked source) reuse
  exact selected source forms made (.direct mono clean)

private theorem compiled (source : Vive.Compiler.fromFiles files = .ok p) :
    ∃ program, check program = .ok p := by
  obtain ⟨_, _, done⟩ := Result.bind_ok source
  obtain ⟨_, _, done⟩ := Result.bind_ok done
  exact ⟨_,done⟩

theorem Image.files {files : Vive.Source.Files} (source : Vive.Compiler.fromFiles files = .ok p)
    (made : p.prepareRoots root = .ok (graph, [])) : Image graph root := by
  rw [Surface.RootSelection.cached_eq] at made
  obtain ⟨_, checked⟩ := compiled source
  exact .reused checked (Vive.Compiler.file_forms source) made

theorem Image.validated {files : Vive.Source.Files} (source : Vive.Compiler.fromFiles files = .ok p)
    (made : p.prepareRoots root = .ok (graph, names)) (v : Selection.Validation src p graph names root)
    (helpers : Selection.ResolvedProgram v.keys.library) : Image graph root := by
  rw [Surface.RootSelection.cached_eq] at made
  obtain ⟨_, checked⟩ := compiled source
  exact selected checked (Vive.Compiler.file_forms source) made (.validated v helpers)

theorem Image.translation {files : Vive.Source.Files} (t : Surface.Translation files root)
    (helpers : Selection.ResolvedProgram t.selected.selection.keys.library) : Image t.selected.graph root :=
  .validated t.loaded t.selected.prepared t.selected.selection helpers

theorem Image.plain {files : Vive.Source.Files} (t : Surface.Translation files root)
    (empty : t.selected.selection.keys.requests = []) : Image t.selected.graph root :=
  .translation t (t.selected.selection.plain empty)

theorem Image.forced (srcForms : RecordForms p.records) (made : lowerKeys p root = .ok graph)
    (v : Selection.Validation src p graph names root) (helpers : Selection.ResolvedProgram v.keys.library) :
    Image graph root :=
  ⟨.validated v helpers, .specialized made, srcForms.perm (lowerKeys_records made), lowerKeys_interned made⟩

theorem Image.decline (h : Image p root) (typed : Typing.WellTyped p.declineAssembly root n) :
    Image p.declineAssembly root :=
  ⟨h.code.decline, h.methods.decline typed, h.records, h.literals.decline⟩

theorem Image.dispatch (h : Image p root) (typed : Typing.WellTyped p root n) :
    Typed.Dispatch p root n :=
  h.methods.dispatch typed (h.code.executable typed).instantiated

/-- On a graph selected from source, the typing and the selection
    justify each typed activation on the actual prefix. Providers
    supply their own typed results and preserve borrowed regions. -/
theorem Image.prefix_ (h : Image g root) (typed : Typing.WellTyped g root n) (tags : Typed.WordTags g.records)
    (found : g.findProc? root = some q) (supplied : Typed.Supplies g m oracle)
    (inputs : HostEntry.Initial g q.decl xs args m) (run : Provider.Prefix g policy oracle q args m state f ks final next) :
    ∃ r, Typed.Later (HostEntry.context (HostEntry.table g xs)) r ∧ Typed.Stores r g m final ∧
      ∃ start, @Typed.Active r g root n policy f.proc start f.pc f.slots :=
  Typed.prefix_stores typed (h.dispatch typed) ((h.code.executable typed).instantiated) h.records tags supplied
    (inputs.stores h.literals) found (inputs.inputs (HostEntry.host_products h.records) typed found) run

theorem Image.returned (h : Image g root) (typed : Typing.WellTyped g root n) (tags : Typed.WordTags g.records)
    (found : g.findProc? root = some q) (supplied : Typed.Supplies g m oracle)
    (inputs : HostEntry.Initial g q.decl xs args m)
    (run : Provider.Execution g policy oracle (Machine.frame q args) [] m state (.returned ok slots) final next) :
    ∃ r, Typed.Later (HostEntry.context (HostEntry.table g xs)) r ∧ Typed.Stores r g m final ∧
      @Typed.Parameters r g.records q.decl (q.decl.liveOnExit ok) slots :=
  Typed.returned_stores typed (h.dispatch typed) (h.code.executable typed).instantiated h.records tags supplied
    (inputs.stores h.literals) found (inputs.inputs (HostEntry.host_products h.records) typed found) run

theorem Image.callable (h : Image g root) (typed : Typing.WellTyped g root n) (tags : Typed.WordTags g.records)
    (ordinary : Typed.Unscheduled g) (local_ : Typed.LocalCalls g root n)
    (found : g.findProc? root = some q) (inputs : HostEntry.Initial g q.decl xs args m) :
    Typed.Outcome g.records q.decl (Scheduler.callable g q args policy fuel m) := by
  have result := Typed.execution_stores (policy := policy) (fuel := fuel) typed (h.dispatch typed) ((h.code.executable typed).instantiated)
    h.records tags ((h.code.executable typed).sequential typed ordinary) local_ (inputs.stores h.literals)
    found (inputs.inputs (HostEntry.host_products h.records) typed found)
  unfold Typed.Unscheduled at ordinary
  simpa only [Scheduler.callable, ordinary, Bool.false_eq_true, ↓reduceIte, bind_pure] using result

/-- Every live incoming loan in the original procedure frame is the
    descriptor supplied by its caller, throughout the selected run. -/
theorem Image.retained (h : Image g root) (typed : Typing.WellTyped g root n) (found : g.findProc? root = some q)
    (given : Provider.Supplies g oracle Typed.Loans.Reply) (arity : args.size = q.decl.args.length)
    (run : Provider.Prefix g policy oracle q args m host f [] mem state) : Typed.Loans.Same q.decl args f.slots :=
  (Typed.Loans.atRoot typed (h.dispatch typed) (h.code.executable typed).instantiated (.enter found) given arity run).2

theorem Image.descriptors (h : Image g root) (typed : Typing.WellTyped g root n) (found : g.findProc? root = some q)
    (given : Provider.Supplies g oracle Typed.Loans.Reply) (arity : args.size = q.decl.args.length)
    (run : Provider.Execution g policy oracle (Machine.frame q args) [] m host (.returned ok slots) mem state) :
    Typed.Loans.Same q.decl args slots :=
  Typed.Loans.returned typed (h.dispatch typed) (h.code.executable typed).instantiated (.enter found) given arity run

/-- In a selected ordinary execution, the resource interpretation
    may grow. Each new named reference or slice still descends from
    a live input of this invocation (see `Typed.Loans.Outcome.ancestor`). -/
theorem Image.origins {r : Resources} (h : Image g root) (typed : Typing.WellTyped g root n)
    (tags : Typed.WordTags g.records) (direct : Typed.Loans.Stored.Valid names g root n)
    (found : g.findProc? root = some q) (supplied : Typed.Loans.Supplies g source oracle names)
    (store : Typed.Stores r g source m) (inputs : @FrameOccupancy.Composition.Inputs r g.records q.decl args)
    (run : Provider.Execution g policy oracle (Machine.frame q args) [] m state (.returned ok slots) final next)
    (payloads : Typed.Loans.Stored.Bound names q.decl args args := by exact Vive.Core.Reference.Typed.Loans.Stored.Bound.empty) :
    ∃ t, Typed.Later r t ∧ Typed.Stores t g source final ∧ @Typed.Loans.Outcome t g.records q.decl args ok slots names :=
  Typed.Loans.returned_stores typed (h.dispatch typed) (h.code.executable typed).instantiated h.records tags
    direct supplied store found inputs run payloads

end ViveProofs.Execution
