-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Mask.Shape
import Vive.Core.Reference.Library.Bytes.Lanes.Arithmetic
import Vive.Core.Reference.Library.Bytes.Lanes.Shift

/-! The provider’s packed tests. Lead masks name two-, three-
    and four-byte demands. The exceptional masks restrict the
    first continuation after E0, ED, F0 and F4. -/
namespace Vive.Core.Reference.Library.UTF8.Mask

open Bytes.Lanes (fill)
def highs (w : UInt64) := w &&& Bytes.Lanes.high
def two (w : UInt64) := highs w &&& (w <<< 1)
def three (w : UInt64) := two w &&& (w <<< 2)
def four (w : UInt64) := three w &&& (w <<< 3)
def need (w : UInt64) := ((two w >>> 8) ||| (three w >>> 16)) ||| (four w >>> 24)
def actual (w : UInt64) := highs w ^^^ two w
def overhang (w : UInt64) := ((two w &&& 128) ||| (three w &&& 0x8080)) ||| (four w &&& 0x808080)
def allowed (w : UInt64) :=
  let bits := w &&& Bytes.Lanes.low
  ((bits + fill 62) ^^^ (bits + fill 11)) &&& two w
def upperLead (w : UInt64) :=
  three w &&& (((w <<< 2) <<< 8) ||| (((w <<< 3) <<< 8) &&& four w))
def upperThree (w : UInt64) := upperLead w &&& (four w ^^^ Endian.maxWord)
def forbidden (w : UInt64) :=
  ((upperLead w >>> 5) ||| (upperThree w >>> 4)) ||| (upperThree w >>> 7)
def difference (w : UInt64) := (w &&& fill 15) ^^^ forbidden w
def eligible (w : UInt64) := (difference w + Bytes.Lanes.low) &&& three w
def accepts (w : UInt64) :=
  highs w = 0 ∨ (allowed w = two w ∧ need w = actual w ∧ overhang w = 0 ∧
    (three w = 0 ∨ eligible w = three w))
instance (w : UInt64) : Decidable (accepts w) := by unfold accepts; infer_instance

end Vive.Core.Reference.Library.UTF8.Mask
