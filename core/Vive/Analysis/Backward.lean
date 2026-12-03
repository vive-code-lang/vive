-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Links

/-! Recompute a site's bit set when a site that it reads changes.
    Reverse instruction order lets a straight-line body converge on
    the initial pass. -/
namespace Vive.Analysis.Backward

abbrev Transfer := Nat → Array Nat → Nat

def walk (transfer : Transfer) (preds : Links) (pending : List Nat) (live : Array Nat) : Array Nat :=
  match pending with
  | [] => live
  | pc :: rest =>
    let incoming := transfer pc live
    if incoming == live[pc]! then walk transfer preds rest live
    else walk transfer preds (preds[pc]! ++ rest) (live.set! pc incoming)
partial_fixpoint

@[inline] def solve (n : Nat) (reads : Nat → List Nat) (transfer : Transfer) : Array Nat :=
  walk transfer (Links.transpose n reads) (List.range n).reverse (Array.replicate n 0)

end Vive.Analysis.Backward
