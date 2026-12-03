-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Hosted.Session
import ViveProofs.Renderer.Floating.Ambient.Leaves.Exit

/-!
# Numerical leaf responses in a shared service environment

All physical inputs are present at the active call site. The numerical
environment determines the possible atomic responses and new state.
The leaf correspondence identifies the C stores on both exits and the
shared session proof recovers the complete post-call invariant.
-/

namespace ViveProofs.Renderer.Floating.Hosted

open Vive.Core Reference Native
open Native.FloatingC.Hosted (Leaf)
open Vive.C.Scalar (Store)
open Ambient

variable {p : Checked} {u : Vive.C.TranslationUnit} {n sym : String}
variable (a : Native.FloatingC.Ambient.Leaf p u.definitions n sym)

theorem numeric_publication (ready : Ready (Leaf.numeric (u := u) a) args store)
    (given : Leaves.Ready a.handler args store xs) (reply : Leaves.Reply a.handler m xs store out) :
    Published (Leaf.numeric (u := u) a) args m out (Leaves.resumed a.handler store out) := by
  refine ⟨Leaves.returned_memory reply,?_,Leaves.typed a given reply,?_,?_⟩
  · exact (Leaves.returned_size given reply).trans ((Leaves.count a).trans (Leaves.length a)).symm
  · have args := Leaves.aligned_of_params a ready.aligned
    exact fun _ _ pos => Leaves.aligned_params a (Leaves.carries given args reply) pos
  · exact fun _ _ pos live _ => Leaves.preserved a pos live given reply

theorem numeric_session (ready : Ready (Leaf.numeric (u := u) a) args cells) :
    Session (Leaf.numeric (u := u) a) env args cells mem st := by
  obtain ⟨_,given⟩ := Leaves.ready a ready.entry (Leaves.aligned_of_params a ready.aligned)
  constructor
  · intro out next reply
    exact ⟨_,(Leaves.run_iff a env.numeric mem given).mpr ⟨out,reply,rfl,rfl⟩,
      numeric_publication a ready given (Leaves.response a given reply)⟩
  · intro ok ret next ran
    obtain ⟨out,reply,rfl,rfl⟩ := (Leaves.run_iff a env.numeric mem given).mp ran
    exact ⟨out,reply,rfl,numeric_publication a ready given (Leaves.response a given reply)⟩

end ViveProofs.Renderer.Floating.Hosted
