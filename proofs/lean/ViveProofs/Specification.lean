-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Specification.Refinement
import ViveProofs.Specification.Progress
import ViveProofs.Packages.Pipeline
import ViveProofs.Typing.Principal
import ViveProofs.Execution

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
open Ownership (Asset)

/-- Read the evidence for the execution path chosen by Scheduler.callable. -/
private def dispatch (c : EntryChecks graph root) : Result (PLift (Execution.Covers c)) := do
  if scheduled : graph.procs.any Capabilities.usesSchedule then
    match tree : c.tree with
    | some (.ok w) => return ⟨by rw [Execution.Covers, if_pos scheduled]; exact ⟨w, tree⟩⟩
    | some (.error e) => throw (reprStr e)
    | none => throw s!"{root}: no scheduled execution certificate"
  else
    match frame : c.frame with
    | .ok cert => return ⟨by rw [Execution.Covers, if_neg scheduled]; exact .inl ⟨cert, frame⟩⟩
    | .error reason =>
      match hosted : c.hosted with
      | some (.ok cert) => return ⟨by rw [Execution.Covers, if_neg scheduled]; exact .inr ⟨cert, hosted⟩⟩
      | some (.error e) => throw (reprStr e)
      | none => throw (reprStr reason)

private theorem dispatch_ok (c : EntryChecks graph root) (covered : Execution.Covers c) :
    (dispatch c).isOk := by
  unfold Execution.Covers at covered
  unfold dispatch
  split
  · rename_i scheduled
    rw [if_pos scheduled] at covered
    obtain ⟨w, hw⟩ := covered
    split <;> first | rfl | simp_all
  · rename_i scheduled
    rw [if_neg scheduled] at covered
    split
    · rfl
    · split <;> first | rfl | simp_all

private theorem composition (c : EntryChecks graph root) (covered : Execution.Covers c) :
    Nonempty (FrameOccupancy.Composition.Certificate (Vive.Compiler.Inspect.declarations graph) graph root true) := by
  unfold Execution.Covers at covered
  split at covered
  · obtain ⟨w, _⟩ := covered
    cases w with
    | ordinary c => exact ⟨c.frame⟩
    | unwind c => exact ⟨c.frame⟩
  · rcases covered with ⟨c, _⟩ | ⟨c, _⟩
    · exact ⟨Interleaving.Hosted.allowProviders c⟩
    · exact ⟨c⟩

/-- Annotations are inferred from this selection, including its chosen
    preservation plan. Coverage follows the runner's scheduling mode. -/
structure Certificate (t : Surface.Selected input src catalog root) where
  notes : Vive.Core.Typing.Notes
  typing : Vive.Core.Typing.Implicit t.graph root (CallFrame.infer t.graph) notes
  covered : Execution.Covers ({} : EntryChecks t.graph root)

/-- Validate the typing and the supported execution fragment of either
    a file selection or a package selection. -/
def check (t : Surface.Selected input src catalog root) : Result (Certificate t) := do
  let c : EntryChecks t.graph root := {}
  match typed : c.types with
  | .error e => throw (reprStr e)
  | .ok n =>
    let d ← dispatch c
    return ⟨n.val, Vive.Core.Typing.certifyWith_sound typed, d.down⟩

/-- For a selected graph, the reader succeeds exactly when there is a
    typing derivation with the inferred preservation plan and the chosen
    dispatch has the corresponding execution proof. -/
theorem check_iff (t : Surface.Selected input src catalog root) :
    (check t).isOk ↔
      (Typing.Resolved t.graph root (CallFrame.infer t.graph) ∧ Typing.MaskFidelity t.graph (CallFrame.infer t.graph)) ∧
        Execution.Covers ({} : EntryChecks t.graph root) := by
  rw [← Typing.certify_iff_faithful, Vive.Core.Typing.certify_iff]
  constructor
  · intro h
    cases eq : check t with
    | ok cert => exact ⟨⟨cert.notes, cert.typing⟩, cert.covered⟩
    | error e => rw [eq] at h; contradiction
  · rintro ⟨typed, covered⟩
    have h := Vive.Core.Typing.certify_iff.mpr typed
    have d := dispatch_ok _ covered
    unfold check
    dsimp only
    split
    · rename_i _ e
      rw [e] at h
      contradiction
    · cases eq : dispatch ({} : EntryChecks t.graph root) with
      | ok c => rfl
      | error reason => rw [eq] at d; contradiction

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

/-- Certify a standalone brace module directly from its source string. -/
def certifyBrace (text root : String) :
    Result (Verified fun t : Surface.BraceTranslation text root => Certificate t.selected) :=
  verify (Surface.certifyBrace text root) fun t => check t.selected

/-- Certify the entry selected by linking the supplied units. -/
def certifyPackage (units : List Vive.Compiler.Package.Unit) (sources : List Vive.Compiler.Package.Admitted)
    (root : String) :
    Result (Verified fun t : Packages.Translation units sources root => Certificate t.selected) :=
  verify (Packages.certify units sources root) fun t => check t.selected

namespace Certificate
variable {t : Surface.Selected input src catalog root} (cert : Certificate t)
include cert

/-- For every concrete execution of the linked graph there is an allowed
    execution of the expanded source with the abstract host. Specifying
    typed replies, resource accounting and receipt retention for the host
    model suffices. The caller's visible slots and newly appended receipts
    account for all resources on success, refusal or synchronous fault. -/
theorem sound (found : t.graph.findProc? root = some proc)
    (inputs : Inputs t.graph.records proc.decl args) (funds : Asset.capacity.frame args ≤ m.held)
    (sim : Providers.Implements impl model related) (hosts : related s u)
    (accounted : Ownership.Accounted t.graph model) (receipts : Ownership.Durable model)
    (ran : Completed t.graph root policy impl args m s result n s') :
    (∃ u', Completed t.whole.meaning root policy model args m u result n u' ∧ related s' u') ∧
      Execution.Exit t.graph.records proc.decl args m result n := by
  obtain ⟨u', allowed, final⟩ := completed_refinement t.whole sim hosts ran
  obtain ⟨_, stop, entry, run, outcome⟩ := (completed_iff t.whole).mp allowed
  cases Option.some.inj (entry.symm.trans found)
  obtain ⟨c⟩ := composition _ cert.covered
  exact ⟨⟨u', allowed, final⟩, Execution.observed c found inputs funds accounted receipts ⟨stop, run, outcome⟩⟩

/-- A proof that all source executions terminate with the client's
    postcondition transfers to all serial executions of the selected
    graph. The model permits each concrete reply, and the worker can
    respond whenever the model can. The public ownership contract then
    holds alongside the postcondition at every terminal state. -/
theorem total_sound (found : t.graph.findProc? root = some proc)
    (inputs : Inputs t.graph.records proc.decl args) (funds : Asset.capacity.frame args ≤ m.held)
    (sim : Providers.Implements impl model related)
    (avail : Providers.PreservesAvailability impl model related) (hosts : related s u)
    (accounted : Ownership.Accounted t.graph model) (receipts : Ownership.Durable model)
    (valid : Correct t.whole.meaning root policy model args m u post) :
    Correct t.graph root policy impl args m s fun result n s' =>
      (∃ u', post result n u' ∧ related s' u') ∧ Execution.Exit t.graph.records proc.decl args m result n := by
  let postImpl := fun result n s' => ∃ u', post result n u' ∧ related s' u'
  obtain ⟨q, entry, done⟩ := total_refinement (impl := impl) (related := related) t.whole valid sim avail hosts
    (concretePost := postImpl)
    (fun _ _ _ u' state ok => ⟨u', ok, state⟩)
  obtain ⟨all, enabled, finite⟩ := Total.characterization.mp done
  refine ⟨q, entry, Total.characterization.mpr ⟨?_, enabled, finite⟩⟩
  intro stop n s' ran
  exact ⟨all _ _ _ ran, (cert.sound found inputs funds sim hosts accounted receipts
    ⟨q, stop, entry, ran, rfl⟩).2⟩

/-- The executable Reference runner dispatches to the scheduler or the
    serial machine. Both paths satisfy the public resource contract. -/
theorem callable (found : t.graph.findProc? root = some proc)
    (inputs : Inputs t.graph.records proc.decl args) (funds : Asset.capacity.frame args ≤ m.held)
    (run : Scheduler.callable t.graph proc args policy fuel m = .ok (stop, n)) :
    Execution.Exit t.graph.records proc.decl args m (Vive.Compiler.Correspondence.Link.outcome stop) n :=
  Execution.callable _ cert.covered found inputs funds run

end Certificate
end ViveProofs.Specification
