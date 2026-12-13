-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Issued

/-! An invariant preserved by project refresh follows every request in the client transcript. -/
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

end Navigation

end ViveProofs.Diagnostics.Editor
