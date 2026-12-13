-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Specification.Refinement
import ViveProofs.Specification.ProgramReport
import ViveProofs.Specification.Progress
import ViveProofs.Packages.Pipeline
import ViveProofs.Typing.Principal
import ViveProofs.Execution.Storage
import ViveProofs.Supplied

/-!
# Certifying a concrete Vive entry

Start with the captured files and an entry name, or with a selection from
the package linker. The result connects the source interpretation to the
actual graph, the inferred typing and the execution certificate for that
graph. The reader uses the witnesses of the compiler's coverage query.
-/

namespace ViveProofs.Specification
open Vive.Core Reference
open Vive.Compiler.ProofReport (EntryChecks)
open FrameOccupancy.Composition (Inputs)
open ViveProofs.Execution (Storage)

/-- Annotations are inferred from this selection, including its chosen
    preservation plan. Coverage follows the runner's scheduling mode. -/
structure Certificate (t : Surface.Selected input src catalog root) where
  notes : Vive.Core.Typing.Notes
  typing : Vive.Core.Typing.Implicit t.graph root (CallFrame.infer t.graph) notes
  storage : Storage
  covered : storage.Covered ({} : EntryChecks t.graph root)

/-- Validate the typing and the supported execution fragment of either
    a file selection or a package selection. -/
def check (t : Surface.Selected input src catalog root) : Result (Certificate t) := do
  let c : EntryChecks t.graph root := {}
  match typed : c.types with
  | .error e => throw (reprStr e)
  | .ok n =>
    let d ← Storage.select c
    return ⟨n.val, Vive.Core.Typing.certifyWith_sound typed, d.val, d.property⟩

/-- For a selected graph, the reader succeeds exactly when there is a
    typing derivation with the inferred preservation plan and the chosen
    dispatch has the corresponding execution proof. -/
theorem check_iff (t : Surface.Selected input src catalog root) :
    (check t).isOk ↔
      (Typing.Resolved t.graph root (CallFrame.infer t.graph) ∧ Typing.MaskFidelity t.graph (CallFrame.infer t.graph)) ∧
        ∃ s : Storage, s.Covered ({} : EntryChecks t.graph root) := by
  rw [← Typing.certify_iff_faithful, Vive.Core.Typing.certify_iff]
  constructor
  · intro h
    cases eq : check t with
    | ok cert => exact ⟨⟨cert.notes, cert.typing⟩, cert.storage, cert.covered⟩
    | error e => rw [eq] at h; contradiction
  · rintro ⟨typed, covered⟩
    have h := Vive.Core.Typing.certify_iff.mpr typed
    have d := (Storage.select_iff _).mpr covered
    unfold check
    dsimp only
    split
    · rename_i _ e
      rw [e] at h
      contradiction
    · cases eq : Storage.select ({} : EntryChecks t.graph root) with
      | ok c => rfl
      | error reason => rw [eq] at d; contradiction

/-- Every entry with the ordinary frame proof has exactly that contract,
    with its original input and provider assumptions. -/
theorem check_frame {t : Surface.Selected input src catalog root} {cert : Certificate t}
    (standard : Execution.Covers ({} : EntryChecks t.graph root))
    (ok : check t = .ok cert) : cert.storage = .frame := by
  unfold check at ok
  dsimp only at ok
  split at ok
  · contradiction
  · rw [Storage.select_frame standard] at ok
    cases ok
    rfl

/-- The loader's translation and evidence for the graph it selected. -/
structure Verified {α : Type} (evidence : α → Type) where
  translation : α
  certificate : evidence translation

private def verify {α : Type} {evidence : α → Type} (load : Result α)
    (reader : (t : α) → Result (evidence t)) : Result (Verified evidence) := do
  let t ← load
  return ⟨t, ← reader t⟩

/-- Produce proofs indexed by one source snapshot and its actual root. -/
def certify (files : Vive.Source.Files) (root : String) (configure : Program → Result Program := pure) :
    Result (Verified fun t : Surface.Translation files root configure => Certificate t.selected) :=
  verify (Surface.certify files root configure) fun t => check t.selected

/-- Bind a standalone source string and certify its entry as a captured file. -/
structure TextCertificate (text root : String) where
  files : Vive.Source.Files
  bound : ({texts := [("<source>",text)]} : Vive.Source.Files).bindFrameImports = .ok files
  program : Verified fun t : Surface.Translation files root => Certificate t.selected

def certifyText (text root : String) : Result (TextCertificate text root) := do
  let ⟨files,bound⟩ ← Result.attach ({texts := [("<source>",text)]} : Vive.Source.Files).bindFrameImports
  return ⟨files,bound,← certify files root⟩

/-- Certify the entry selected by linking the supplied units. -/
def certifyPackage (units : List Vive.Compiler.Package.Unit) (sources : List Vive.Compiler.Package.Admitted)
    (root : String) :
    Result (Verified fun t : Packages.Translation units sources root => Certificate t.selected) :=
  verify (Packages.certify units sources root) fun t => check t.selected

/-- Replay a captured client and its explicitly supplied Core library, then
    certify the worker selected by that combined compilation. -/
def certifyClient (snapshot : Supplied.Snapshot) (root : String) :
    Result (Verified fun t : Supplied.Translation snapshot root => Certificate t.selected) :=
  verify (Supplied.certify snapshot root) fun t => check t.selected

namespace Certificate
variable {t : Surface.Selected input src catalog root} (cert : Certificate t)
include cert

/-- For every concrete execution of the linked graph there is an allowed
    execution of the expanded source with the abstract host. Specifying
    typed replies, resource accounting and receipt retention for the host
    model suffices. The returned frame, remaining pool contents and newly
    appended receipts account for assets under the selected discipline. -/
theorem sound (found : t.graph.findProc? root = some proc)
    (inputs : Inputs t.graph.records proc.decl args) (world : cert.storage.Initial t.graph.records proc.decl args m)
    (sim : Providers.Implements impl model related) (hosts : related s u)
    (accounted : cert.storage.Accounted t.graph model) (receipts : Ownership.Durable model)
    (ran : Completed t.graph root policy impl args m s result n s') :
    (∃ u', Completed t.whole.meaning root policy model args m u result n u' ∧ related s' u') ∧
      cert.storage.Post t.graph.records proc.decl args m result n := by
  obtain ⟨u', allowed, final⟩ := completed_refinement t.whole sim hosts ran
  obtain ⟨_, stop, entry, run, outcome⟩ := (completed_iff t.whole).mp allowed
  cases Option.some.inj (entry.symm.trans found)
  rw [← outcome]
  rw [← outcome] at allowed
  exact ⟨⟨u', allowed, final⟩, cert.covered.run found inputs world accounted receipts run⟩

/-- A proof that all source executions terminate with the client's
    postcondition transfers to all serial executions of the selected
    graph. The model permits each concrete reply, and the worker can
    respond whenever the model can. The public ownership contract then
    holds alongside the postcondition at every terminal state. -/
theorem total_sound (found : t.graph.findProc? root = some proc)
    (inputs : Inputs t.graph.records proc.decl args) (world : cert.storage.Initial t.graph.records proc.decl args m)
    (sim : Providers.Implements impl model related)
    (avail : Providers.PreservesAvailability impl model related) (hosts : related s u)
    (accounted : cert.storage.Accounted t.graph model) (receipts : Ownership.Durable model)
    (valid : Correct t.whole.meaning root policy model args m u post) :
    Correct t.graph root policy impl args m s fun result n s' =>
      (∃ u', post result n u' ∧ related s' u') ∧ cert.storage.Post t.graph.records proc.decl args m result n := by
  let postImpl := fun result n s' => ∃ u', post result n u' ∧ related s' u'
  obtain ⟨q, entry, done⟩ := total_refinement (impl := impl) (related := related) t.whole valid sim avail hosts
    (concretePost := postImpl)
    (fun _ _ _ u' state ok => ⟨u', ok, state⟩)
  obtain ⟨all, enabled, finite⟩ := Total.characterization.mp done
  refine ⟨q, entry, Total.characterization.mpr ⟨?_, enabled, finite⟩⟩
  intro stop n s' ran
  exact ⟨all _ _ _ ran, (cert.sound found inputs world sim hosts accounted receipts
    ⟨q, stop, entry, ran, rfl⟩).2⟩

/-- The executable Reference runner dispatches to the scheduler or the
    serial machine. Both paths satisfy the public resource contract. -/
theorem callable (found : t.graph.findProc? root = some proc)
    (inputs : Inputs t.graph.records proc.decl args) (world : cert.storage.Initial t.graph.records proc.decl args m)
    (run : Scheduler.callable t.graph proc args policy fuel m = .ok (stop, n)) :
    cert.storage.Post t.graph.records proc.decl args m (Vive.Compiler.Correspondence.Link.outcome stop) n :=
  cert.covered.callable found inputs world run

end Certificate
end ViveProofs.Specification
