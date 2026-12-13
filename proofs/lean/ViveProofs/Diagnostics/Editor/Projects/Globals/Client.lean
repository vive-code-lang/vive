-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Globals.Query
import ViveProofs.Diagnostics.Editor.Projects.Source
import ViveProofs.Diagnostics.Editor.Navigation.Client
import ViveProofs.Diagnostics.Editor.Projects.Refresh.Selected

/-! In a configured session, resolution of a private global follows the installed package and source file through the actual definition reply. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Globals
open Vive.Editor

open Vive.Compiler.Package (Admitted)
open Lean (toJson)
open Navigation (Pos Requested Issued)

structure Owner (project : Project) (file : OpenFile) where
  spec : PackageInput
  image : PackageImage
  source : Admitted
  member : spec ∈ project.packages
  acquired : project.images[spec.request.identity]? = some (.ok image)
  served : image.admitted = some source
  owns : image.docs.toList.any (·.2.path == file.index.doc.path)
  indexed : file.index = Project.index file.index.doc spec image (State.dependencies project spec) source
  publisher : PackageInput
  registered : publisher ∈ project.packages
  package_ : publisher.request.identity = spec.request.identity
  build : Built publisher image source

theorem owner (valid : Admissible p) (run : Issued k f) (active : run.reviewer.project = some p)
    (read : p.index? f.index.doc = some idx) (ok : idx.error = none) : Nonempty (Owner p f) := by
  have chosen : run.reviewer.project.bind (·.index? f.index.doc) = some idx := by rw [active];exact read
  have selected := run.run
  rw [Refresh.selected_validation chosen] at selected
  have eq := (Returned.given.mp selected).1
  cases State.assigned read with
  | error => cases ok
  | source member img valid_ source =>
    obtain ⟨provider,registered,name_,pub⟩ := valid _ _ img
    obtain ⟨built⟩ := pub.built valid_
    exact ⟨⟨_,_,_,member,img,valid_,source,eq.symm,_,registered,name_,built⟩⟩

def Owner.target {f : OpenFile} (o : Owner p f) (k : String) := (last f.index.doc o.image k).bind (·.location)

theorem Owner.focus {f : OpenFile} (o : Owner p f) (hit : o.target k = some loc) : Globals.focus f.index k = some loc := by
  obtain ⟨sym,found,where_⟩ := Option.bind_eq_some.mp hit
  exact (congrArg (fun i => Globals.focus i k) o.indexed).trans ((frame_index found).trans where_)

/-- An arbitrary observed definition request uses the index issued
    for its live buffer. If supplied by a successful package reader,
    a private target in that buffer determines the exact wire reply. -/
theorem client (started : Reviewed initial_) (history : State.Transcript input out (State.fresh provider initial_) false u xs res v)
    (member : x ∈ xs) (msg : x.message = .request rid Navigation.method params)
    (who : Requested x.server (toJson params) f pos) (ref : Reference f.index pos k) :
    ∃ run : Issued f.index.doc.path f, ∀ (project : Project) (idx : Index), run.reviewer.project = some project →
      project.index? f.index.doc = some idx → idx.error = none → ∃ o : Owner project f,
        ∀ loc, o.target k = some loc → Returned (State.answer out rid (toJson loc)) x.received () x.sent := by
  have seen := history.observed .start _ member
  have checked := Navigation.follows history stable (.start started) _ member
  obtain ⟨source,ok⟩ := checked.index seen.session who
  refine ⟨source,?_⟩
  intro p idx active read fresh
  obtain ⟨o⟩ := owner (ok p active) source active read fresh
  exact ⟨o,fun _ hit => answer seen msg who ref (o.focus hit)⟩

end Projects.Globals

end ViveProofs.Diagnostics.Editor
