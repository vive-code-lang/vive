-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Refresh.Range
import ViveProofs.Diagnostics.Editor.Broadcast.Delivery
import ViveProofs.Diagnostics.Editor.Projects.Inventory
import ViveProofs.Diagnostics.Editor.Navigation.Client

/-! Package rejection provenance at every observed exchange, including the updated server that publishes a notification. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Refresh
open Vive.Editor
open Returned

open Broadcast (present Delivery)
open State (Session Transcript)
open Navigation (Tracks)
open Lean (Json)

def ConfiguredAt (xs : Array PackageInput) (active : Option Project) :=
  ∃ p, active = some p ∧ p.packages = xs ∧ Explained p

theorem configured (ok : Returned (Project.load args) u p v) : ConfiguredAt p.packages (some p) :=
  ⟨p,rfl,rfl,by simp [Explained,Complete,empty_images ok]⟩

theorem stable : Navigation.Stable (ConfiguredAt xs) := by
  rintro _ texts path u next v ⟨p,rfl,start,ok⟩ read
  obtain ⟨p',_,load_,done_⟩ := then_.mp read
  obtain ⟨rfl,_⟩ := given.mp done_
  exact ⟨_,rfl,(same_packages load_).trans start,ok.after load_⟩

/-- The reviewer in a configured session checked either a document
    outside the manifest's current assignment or the indicated
    package. The latter traces its first refusal; dependency order
    ties the entire causal path to the latest refresh. -/
structure Result (xs : Array PackageInput) (out : IO.FS.Stream) (s : Server) (uri : String) (payload : Json) extends Published out s uri payload where
  project : Project
  active : s.project = some project
  manifest : project.packages = xs
  cause : project.index? file.index.doc = none ∨ ∃ pick : Rejection project file.index.doc origin.error,
    (∃ texts, Explains xs texts (identity pick.spec) origin.error) ∧
    (ProvidersFirst [] xs.toList → Nonempty (Reported round project file.index.doc origin.error))

theorem result (session : Session out s) (valid : ConfiguredAt xs s.project) (shown : present s.published uri j) :
    Nonempty (Result xs out s uri j) := by
  obtain ⟨p,active,manifest,ok⟩ := valid
  obtain ⟨a⟩ := published session shown
  refine ⟨⟨a,p,active,manifest,?_⟩⟩
  cases hit : p.index? a.file.index.doc with
  | none => exact .inl rfl
  | some idx =>
    obtain ⟨pick⟩ := (issued a.origin active hit).2
    refine .inr ⟨pick,?_,?_⟩
    · rw [←manifest]
      exact ok _ _ pick.read
    · intro order
      exact a.fromProject p _ active (manifest ▸ order) hit

/-- At every observed client request, each existing project-backed
    diagnostic originates in a listed package and its ordered
    dependency chain. When the loader placed providers before their
    consumers, the issue's check used the exact current overlay. -/
theorem client (load_ : Returned (Project.load args) start p stop)
    (history : Transcript input out (State.fresh provider (some p)) false u xs res v)
    (member : x ∈ xs) (shown : present x.server.published uri j) : Nonempty (Result p.packages out x.server uri j) :=
  result (history.observed .start _ member).session (Navigation.follows history stable (Tracks.start (configured load_)) _ member).project shown

theorem delivered (load_ : Returned (Project.load args) start p stop)
    (history : Transcript input out (State.fresh provider (some p)) false u xs res v)
    (member : x ∈ xs) (reply : Delivery x out method params) (shown : present reply.server.published uri j) :
    Nonempty (Result p.packages out reply.server uri j) := by
  have before_ := Navigation.follows history stable (Tracks.start (configured load_)) _ member
  exact result reply.session (before_.notify stable reply.actual).project shown

end Projects.Refresh

end ViveProofs.Diagnostics.Editor
