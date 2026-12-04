-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Refresh.Current
import ViveProofs.Diagnostics.Editor.Broadcast.Origin

/-! The selected error in an open document identifies the exact failed manifest input and its source check. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Refresh
open Vive.Editor
open Returned

structure Rejection (p : Project) (doc : Document) (msg : String) where
  spec : PackageInput
  member : spec ∈ p.packages
  read : p.images[identity spec]? = some (.error msg)
  under : doc.path.startsWith (spec.request.directory ++ "/")
  lookup : p.index? doc = some {doc,error := some msg}

theorem selected {p : Project} (hit : p.index? doc = some idx) (bad : idx.error = some msg) :
    Nonempty (Rejection p doc msg) := by
  cases State.assigned hit with
  | error member image under =>
    cases Option.some.inj bad
    exact ⟨⟨_,member,image,under,hit⟩⟩
  | @source spec img a _ _ _ _ =>
    have valid := congrArg Prod.snd (State.image_review doc (spec := spec) (img := img) (deps := State.dependencies p spec) (a := a))
    cases valid.symm.trans bad

theorem selected_validation {s : Server} (hit : s.project.bind (·.index? doc) = some i) :
    validate doc tab s = pure i := by
  unfold validate
  rw [hit]
  rfl

theorem issued {f : OpenFile} (o : Broadcast.Origin s f uri payload) (pr : s.project = some p)
    (picked : p.index? f.index.doc = some i) : i = f.index ∧ Nonempty (Rejection p f.index.doc o.error) := by
  have ready : o.reviewer.project.bind (·.index? f.index.doc) = some i := by rw [o.project,pr]; exact picked
  have run := o.validation
  rw [selected_validation ready] at run
  have eq := (given.mp run).1
  subst i
  exact ⟨rfl,selected picked o.rejected⟩

theorem project_read (r : Broadcast.Round old stream c u next v) (found : next.project = some p) :
    ∃ prior, old.project = some prior ∧ Returned (prior.refresh old.texts c) u p r.loaded := by
  have read := r.read
  rw [←r.projected,found] at read
  cases prev : old.project with
  | none => rw [prev] at read; cases (given.mp read).1
  | some prior =>
    rw [prev] at read
    obtain ⟨_,_,actual,done_⟩ := then_.mp read
    obtain ⟨final_,rfl⟩ := given.mp done_
    cases Option.some.inj final_
    exact ⟨prior,rfl,actual⟩

theorem same_packages {prior : Project} (read : Returned (prior.refresh texts c) u p v) : p.packages = prior.packages := by
  obtain ⟨_,_,rfl⟩ := refresh_iff.mp read
  rfl

structure Reported (r : Broadcast.Round old stream c u next v) (p : Project) (doc : Document) (msg : String) where
  prior : Project
  old_ : old.project = some prior
  selection : Rejection p doc msg
  source : Source prior old.texts c u p r.loaded (identity selection.spec) msg

/-- A project-backed diagnostic sent from the resulting editor state
    follows the precise path of an actual check in this refresh. -/
theorem reported (r : Broadcast.Round old stream c u next v) (o : Broadcast.Origin next f uri payload)
    (pr : next.project = some p) (order : ProvidersFirst [] p.packages.toList) (picked : p.index? f.index.doc = some i) :
    Nonempty (Reported r p f.index.doc o.error) := by
  obtain ⟨prior,prev,run⟩ := project_read r pr
  obtain ⟨sel⟩ := (issued o pr picked).2
  have same := same_packages run
  obtain ⟨source_⟩ := (origin_iff (p := prior) (spec := sel.spec) (by rwa [←same]) (by rw [←same];exact sel.member)).mp ⟨run,sel.read⟩
  exact ⟨⟨_,prev,sel,source_⟩⟩

end Projects.Refresh

end ViveProofs.Diagnostics.Editor
