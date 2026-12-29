-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Refresh.Published
import ViveProofs.Diagnostics.Editor.Broadcast.Document
import ViveProofs.Diagnostics.Editor.Projects.Message

/-! An addressed package rejection propagates to the URI, version and exact range of its original live target, including across package boundaries. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Refresh
open Vive.Editor
open Returned

open Vive.Surface.Frame.LocatedMessage (render)
open _root_.System (FilePath)
open Vive.Surface.ModuleGraph (overlayPath)
open Lean (toJson)

theorem Complaint.address {file : String} (i : Complaint spec texts msg) (raw : i.reason.toString = render (some file) n addr why)
    (nonempty : ¬file.isEmpty) (known : file ∈ Project.locations spec.request texts.keys)
    (max_ : Maximal (Project.locations spec.request texts.keys) i.reason.toString file)
    (found : Returned (overlayPath (Project.onDisk spec.request file)) i.failure path_ v) :
    msg = render (some path_.toString) n addr why := by
  have loc := i.located
  rw [raw] at loc max_
  have moved := addressed (deps := i.deps) nonempty known max_ found
  exact (EStateM.Result.ok.inj (loc.symm.trans moved)).1

private theorem full (from_ : FilePath) (abs_ : (FilePath.mk file).isAbsolute) : (from_ / file).toString = file := by
  change (FilePath.join from_ (FilePath.mk file)).toString = file
  simp [FilePath.join,abs_]

private theorem unbound {doc : Document} (canonical : (FilePath.mk path_).isAbsolute) (nonempty : ¬path_.isEmpty) :
    (Index.pathFor {doc,error := some msg} (Problem.atAddress path_ n addr why)) = path_ := by
  unfold Index.pathFor
  rw [(address path_ why n addr).1]
  split
  · rename_i h
    exact (eq_of_beq ((Bool.or_eq_true _ _).mp h |>.resolve_left nonempty)).symm
  · simpa only [Std.HashMap.getD_empty] using full ((FilePath.mk doc.path).parent.getD ".") canonical

/-- After propagation to any dependent package the server uses the
    addressed live document, even if it is open under a different
    owner than the one that contributed this problem. -/
theorem Published.visible {path_ : String} {r : Published out s uri j} (t : State.Session out s)
    (project : s.project = some p) (via : Reported r.round p r.file.index.doc r.origin.error)
    (source : r.origin.error = render (some path_) n addr why)
    (nonempty : ¬path_.isEmpty) (canonical : (FilePath.mk path_).isAbsolute)
    (max_ : Maximal (paths r.file.index r.origin.reviewer) r.origin.error path_)
    (positive : 0 < n) (live : s.docs[path_]? = some dest) :
    uri = dest.uri ∧ r.previous.texts[path_]? = some dest.index.doc.map.source ∧
      ∃ range, Payload dest.index.doc (Problem.atAddress path_ n addr why) range j ∧
        Position.Region path_ dest.index.doc.map.source (Problem.atAddress path_ n addr why) range ∧
        (Unique s dest → (Broadcast.notification s uri).param.getObjVal? "version" = .ok (toJson dest.version)) := by
  obtain ⟨_,active,_⟩ := Broadcast.lookup r.origin.review.symm live
  have found : r.origin.problem = Problem.atAddress path_ n addr why := by
    unfold Broadcast.Origin.problem
    rw [source] at max_ ⊢
    exact recognized_render (opened active) max_
  have key : r.origin.path = path_ := by
    unfold Broadcast.Origin.path
    rw [found]
    have keep := Published.project_content project via
    exact (congrArg (fun idx : Index => idx.pathFor (Problem.atAddress path_ n addr why)) keep).trans (unbound canonical nonempty)
  obtain ⟨doc,at_,report⟩ := r.origin.document
  rw [key] at at_
  obtain ⟨eq,uri_⟩ := at_.buffer live
  rw [eq,found] at report
  have text := (r.live_text path_).trans (Buffers.active live)
  let issue := Problem.atAddress path_ n addr why
  obtain ⟨area,payload_⟩ := payload dest.index.doc issue (issue.links r.file.index r.origin.reviewer)
  rw [report] at payload_
  refine ⟨uri_,text,area,payload_,?_,?_⟩
  · exact Position.region (by rwa [(address ..).2.1]) ((t.opened live) ▸ payload_.selected)
  · intro same
    rw [uri_]
    exact version live same

end Projects.Refresh

end ViveProofs.Diagnostics.Editor
