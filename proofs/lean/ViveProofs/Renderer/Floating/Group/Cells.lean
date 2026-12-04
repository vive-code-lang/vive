-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Group.Routes

/-!
# Representations of typed numeric arguments

A live Core value of a type accepted by the mixed carrier map
has a physical representation. The slot relation from local
instructions supplies the corresponding bits at call sites.
-/

namespace ViveProofs.Renderer.Floating.Group

open Vive.Core Reference Native
open Vive.C.Scalar (Store CType Cell)
open Native.FloatingC.Group (Member Bridge)
open FrameOccupancy.Composition (Shaped)
open Native.FloatingC.Workers (storage)

abbrev Carries := Flow.Carries

theorem encodable [Reference.Resources] (shape : Shaped rs (FrameOccupancy.Composition.layout rs t) v) (kind : storage t = some ty) :
    ∃ n, representation v = some n := by
  cases t <;> try contradiction
  all_goals cases shape; exact ⟨_,rfl⟩

end ViveProofs.Renderer.Floating.Group
