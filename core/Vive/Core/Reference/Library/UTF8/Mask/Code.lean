-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Mask.Shape
import Vive.Core.Reference.Library.Bytes.Lanes.Compare

/-! The provider’s packed tests. Lead masks name two-, three-
    and four-byte demands. The exceptional masks restrict the
    first continuation after E0, ED, F0 and F4. -/
namespace Vive.Core.Reference.Library.UTF8.Mask

open Bytes.Lanes (fill atLeast equalMask)
def highs (w : UInt64) := w &&& Bytes.Lanes.high
def two (w : UInt64) := highs w &&& (w <<< 1)
def three (w : UInt64) := two w &&& (w <<< 2)
def four (w : UInt64) := three w &&& (w <<< 3)
def need (w : UInt64) := ((two w >>> 8) ||| (three w >>> 16)) ||| (four w >>> 24)
def actual (w : UInt64) := highs w ^^^ two w
def overhang (w : UInt64) := ((two w &&& 128) ||| (three w &&& 0x8080)) ||| (four w &&& 0x808080)
def allowed (w : UInt64) := atLeast w (fill 194) &&& two w
def exceptional (w : UInt64) := atLeast w (fill 245)
def after (w : UInt64) (b : UInt8) := equalMask w (fill b) >>> 8
def bad (w : UInt64) :=
  let a := w <<< 2
  let b := (w <<< 3) ||| a
  let e0 := after w 224
  let ed := after w 237
  let f0 := after w 240
  let f4 := after w 244
  ((((e0 &&& a) ^^^ e0) ||| (ed &&& a)) ||| ((f0 &&& b) ^^^ f0)) ||| (f4 &&& b)
def accepts (w : UInt64) :=
  highs w = 0 ∨ (need w = actual w ∧ overhang w = 0 ∧ allowed w = two w ∧
    (three w = 0 ∨ (exceptional w = 0 ∧ bad w = 0)))
instance (w : UInt64) : Decidable (accepts w) := by unfold accepts; infer_instance

end Vive.Core.Reference.Library.UTF8.Mask
