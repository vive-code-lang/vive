-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Source
import ViveProofs.Diagnostics.Editor.Navigation.GoTo

/-! Provenance of typed local definitions through every refresh of an actual configured project server. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects
open Vive.Editor
open Navigation (Supplies Bound Target Requested)
open Lean (toJson)
open State (Transcript)

/-- Provenance of a typed use for the project reader or either
    standalone frontend chosen by the client. -/
def Located (p : Option Project) (b : Bound doc fn pos sym) :=
  b.original ∨ ∃ image, p = some image ∧ Nonempty (Source image doc fn)

theorem supplied (reader : Supplies d tab s u v fn) (binding : Bound d fn pos sym)
    (valid : Reviewed s.project) : Located s.project binding := by
  cases reader with
  | project owner spec chosen received _ src member file =>
    obtain ⟨file⟩ := file
    exact .inr ⟨_,owner,source (valid _ owner) spec chosen received src member file⟩
  | scalar loaded _ ok selected => exact .inl (Navigation.direct_origin loaded ok selected binding)
  | mixed loaded _ source selected => exact .inl (Navigation.mixed_origin loaded source selected binding)

theorem definition (history : Transcript input out (State.fresh provider initial_) false u xs res v)
    (seed : Reviewed initial_) (member : x ∈ xs) (msg : x.message = .request rid Navigation.method params)
    (who : Requested x.server (toJson params) file pos) (picked : Navigation.Selection file.index pos sym r)
    (tracked : (file.index.uses[picked.source.area.start]?).isSome) :
    ∃ dest : Target file picked.source.area.start sym, Located dest.issuance.reviewer.project dest.binding ∧ Returned
      (State.answer out rid (toJson (file.index.doc.atToken dest.binding.token))) x.received () x.sent := by
  obtain ⟨dest,inv,sent⟩ := Navigation.traced_definition history stable seed member msg who picked tracked
  exact ⟨dest,supplied dest.supply dest.binding inv,sent⟩

/-- For a configured project loaded by the production reader, any
    finite request history that selects a checked variable returns its
    exact registered binder. The project case identifies the checked
    package worker and original file parsed from the live buffer. -/
theorem project_definition (load_ : Returned (Project.load args) start p stop)
    (history : Transcript input out (State.fresh provider (some p)) false u xs res v)
    (member : x ∈ xs) (msg : x.message = .request rid Navigation.method params)
    (who : Requested x.server (toJson params) file pos)
    (read : Navigation.under file.index.doc pos = some use) (hit : file.index.uses[file.index.doc.start use]? = some sym) :
    ∃ dest : Target file (file.index.doc.start use) sym, Located dest.issuance.reviewer.project dest.binding ∧ Returned
      (State.answer out rid (toJson (file.index.doc.atToken dest.binding.token))) x.received () x.sent := by
  have seen := history.observed .start _ member
  have doc := seen.session.opened (seen.session.selected who.live).2.1
  obtain ⟨pick,_,at_⟩ := Navigation.selected_use doc read hit
  rw [at_] at hit ⊢
  exact definition history (reviewed load_) member msg who pick (by simp [hit])

end Projects

end ViveProofs.Diagnostics.Editor
