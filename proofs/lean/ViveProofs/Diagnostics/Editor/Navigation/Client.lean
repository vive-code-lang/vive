-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Document

/-! Through the complete client session, every standalone checked definition points to its lexical binding in the live source buffer. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

open State (Observed Transcript)
open Lean (toJson)

theorem Tracks.dispatch (track : Tracks inv s) (stable : Stable inv) (h : State.Handles s out flag msg u (.next t b) v) :
    Tracks inv t := by
  rcases h.advances with rfl | ⟨_,_,run⟩
  · exact track
  · exact track.notify stable run

theorem follows (path : Transcript input out s flag u xs res v) (stable : Stable inv) (seed : Tracks inv s) :
    ∀ x ∈ xs, Tracks inv x.server := by
  induction path with
  | pause => simp
  | exit read reply =>
    intro x mem
    cases List.mem_singleton.mp mem
    exact seed
  | next read reply rest ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact seed
    · exact ih (seed.dispatch stable reply) x later

/-- Every indexed definition answer has a checked binding from an
    earlier review, with any stable invariant of the initial project. -/
theorem traced_definition (history : Transcript input out (State.fresh provider initial_) false u xs res v)
    (stable : Stable inv) (seed : inv initial_) (member : x ∈ xs) (msg : x.message = .request rid method params)
    (who : Requested x.server (toJson params) file pos) (picked : Selection file.index pos sym r)
    (tracked : (file.index.uses[picked.source.area.start]?).isSome) :
    ∃ dest : Target file picked.source.area.start sym, inv dest.issuance.reviewer.project ∧ Returned
      (State.answer out rid (toJson (file.index.doc.atToken dest.binding.token))) x.received () x.sent := by
  have seen := history.observed .start _ member
  have live := follows history stable (.start seed) _ member
  obtain ⟨target,good⟩ := protected_target (live.index seen.session who) (picked.typed tracked).1
  exact ⟨target,good,target.sent seen msg who picked⟩

private theorem unconfigured : Stable (· = none) := by
  intro prior texts path u p v eq read
  subst prior
  exact (Returned.given.mp read).1.symm

/-- For a standalone editor using the scalar or mixed reader, every
    typed definition answer in a protocol transcript returns the binder
    from the original declaration tree of the exact current client
    buffer. This also applies to each finite prefix of a live session. -/
theorem buffer_definition (history : Transcript input out (State.fresh provider none) false u xs res v)
    (member : x ∈ xs) (msg : x.message = .request rid method params)
    (who : Requested x.server (toJson params) file pos) (picked : Selection file.index pos sym r)
    (tracked : (file.index.uses[picked.source.area.start]?).isSome) :
    ∃ dest : Target file picked.source.area.start sym, dest.binding.original ∧ Returned
      (State.answer out rid (toJson (file.index.doc.atToken dest.binding.token))) x.received () x.sent := by
  obtain ⟨dest,direct,sent⟩ := traced_definition history unconfigured rfl member msg who picked tracked
  exact ⟨dest,dest.supply.original dest.binding direct,sent⟩

end Navigation

end ViveProofs.Diagnostics.Editor
