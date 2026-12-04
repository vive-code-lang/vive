-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Relocate.Model
import Vive.C.Scalar.Ordered.Trips
import Vive.C.Scalar.Ordered.Span
import Vive.C.Scalar.Ordered.Span.Formula

/-! The ordered preheader tests a decrement-to-zero trip and the
    two byte spans. The final lane executes in the ordinary body. -/
namespace Vive.C.Views.Relocate

open Scalar.Ordered (CountParams)

def countdown : CountParams := ⟨true,1,false,0,.different,false⟩

def window (down : Bool) (count len start : UInt64) : Scalar.Ordered.Span.Arguments :=
  if down then ⟨count,len,1,start,false,1,true,1,true,1⟩ else Scalar.Ordered.Span.contiguous count len start

def Job.window (j : Job) (count start : UInt64) := Relocate.window j.down count j.view.len start

def Job.test (j : Job) (minimum : UInt64) : Bool :=
  let result := Scalar.Ordered.Trips.result j.laps 0 countdown
  result.admitted && result.value.any fun k => k ≥ minimum &&
    (j.window k j.src).accepts && (j.window k j.dst).accepts && k > 1

def Job.require (j : Job) (trip : Scalar.Ordered.Trips.Checked header) (span : Scalar.Ordered.Span.Checked header)
    (minimum : UInt64) : Option Bool := do
  let trip ← trip.run j.laps 0 countdown
  if !trip.admitted then return false
  let k ← trip.value
  if k < minimum then return false
  if !(← span.run (j.window k j.src)) then return false
  if !(← span.run (j.window k j.dst)) then return false
  return k > 1

end Vive.C.Views.Relocate
