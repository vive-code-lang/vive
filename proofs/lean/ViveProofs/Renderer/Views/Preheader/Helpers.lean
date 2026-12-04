-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Preheader
import ViveProofs.Renderer.Ordered.Trips
import ViveProofs.Renderer.Ordered.Span

/-! Supplying the parsed header keeps every branch and captured
    count. A refused count can write the private temporary, which
    the remaining C expressions leave unobserved by short circuit. -/
namespace ViveProofs.Renderer.Views.Preheader
open Vive Vive.C.Views Vive.C.Views.Preheader

open Core.Native.ViewC.Group.Preheader (valid Ready)
open C.Scalar.Ordered (Count)
variable (trip : C.Scalar.Ordered.Trips.Checked header) (span : C.Scalar.Ordered.Span.Checked header)

theorem measure {get : C.Scalar.Lookup} (read : valid f pc n) : count (supplied trip span) get n = count standard get n := by
  cases n with
  | inline => rfl
  | runtime x y p =>
    have run (a b) : (supplied trip span).count a b p = standard.count a b p := Renderer.Ordered.Trips.evaluated trip read.2.2
    simp only [count,run]

private theorem window : (supplied trip span).span = standard.span := by
  funext a
  exact Renderer.Ordered.Span.evaluated span a

private theorem tested (get : C.Scalar.Lookup) (k : UInt64) : clause (supplied trip span) get k = clause standard get k := by
  funext test_
  cases test_
  · rfl
  · simp only [clause,window trip span]

theorem installed (ok : Ready f pc g) (get : C.Scalar.Lookup) : g.eval (supplied trip span) get = g.eval standard get := by
  simp only [C.Views.Preheader.Guard.eval,measure trip span ok.count,tested trip span]

theorem dispatch (d : C.Views.Preheader.Dispatch) (ok : Ready f pc d.toGuard) (get : C.Scalar.Lookup) :
    d.choose get (supplied trip span) = d.choose get := by
  rw [Dispatch.choose,installed trip span ok]
  rfl

end ViveProofs.Renderer.Views.Preheader
