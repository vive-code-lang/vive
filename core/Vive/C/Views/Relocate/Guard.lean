-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Relocate.Model
import Vive.C.Scalar.Ordered.Span
import Vive.C.Scalar.Ordered.Span.Formula

/-! The ordered preheader tests a decrement-to-zero trip and the
    two byte spans. The final lane executes in the ordinary body. -/
namespace Vive.C.Views.Relocate

def window (down : Bool) (count len start : UInt64) : Scalar.Ordered.Span.Arguments :=
  if down then ⟨count,len,1,start,false,1,true,1,true,1⟩ else Scalar.Ordered.Span.contiguous count len start

def Job.window (j : Job) (start : UInt64) := Relocate.window j.down j.laps j.view.len start

def Job.test (j : Job) (minimum : UInt64) : Bool :=
  j.laps ≥ minimum && (j.window j.src).accepts && (j.window j.dst).accepts && j.laps > 1

def Job.require (j : Job) (span : Scalar.Ordered.Span.Checked header)
    (minimum : UInt64) : Option Bool := do
  if j.laps == 0 || j.laps < minimum then return false
  if !(← span.run (j.window j.src)) then return false
  if !(← span.run (j.window j.dst)) then return false
  return j.laps > 1

end Vive.C.Views.Relocate
