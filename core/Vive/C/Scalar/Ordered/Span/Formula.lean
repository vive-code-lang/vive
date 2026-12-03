-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Span.Model

/-! The word operations performed by the span helper. Short-circuit
    tests protect each division and the first-address computation. -/
namespace Vive.C.Scalar.Ordered.Span

def contiguous (count extent base : UInt64) : Arguments :=
  ⟨count,extent,1,base,false,1,false,0,false,1⟩

def large (base scale limit : UInt64) := scale != 0 && limit/scale < base

def Arguments.source (a : Arguments) : Option UInt64 :=
  let product := a.base * a.scale
  if a.subtractBase then
    if a.subtractOffset || large a.base a.scale a.offset then none
    else some (a.offset-product)
  else if large a.base a.scale Forward.maximum then none
    else Runtime.shift? product a.subtractOffset a.offset

def Arguments.missing (a : Arguments) (first : UInt64) := a.extent < first || a.extent-first < a.width

def Arguments.room (a : Arguments) (first : UInt64) := if a.down then first else a.extent-first-a.width

def Arguments.enough (a : Arguments) (first : UInt64) := a.step == 0 || a.count-1 ≤ a.room first / a.step

def Arguments.within (a : Arguments) (first : UInt64) := !a.missing first && a.enough first

def Arguments.accepts (a : Arguments) := a.count == 0 || a.source.any a.within

end Vive.C.Scalar.Ordered.Span
