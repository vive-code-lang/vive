-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Links

/-! Recompute a site's bit set when a site that it reads changes.
    Order straight-line dependencies before their readers, including
    chains emitted in descending program order. -/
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

/-- A later site can be the sole reader of an earlier one. Start such
    chains at the low end. The worklist handles all remaining dependencies. -/
def frontier (n : Nat) (preds : Links) : List Nat :=
  let (back,straight) := (List.range n).partition fun pc =>
    match preds[pc]! with | [reader] => reader > pc | _ => false
  back ++ straight.reverse

@[inline] def solve (n : Nat) (reads : Nat → List Nat) (transfer : Transfer) : Array Nat :=
  let preds := Links.transpose n reads
  walk transfer preds (frontier n preds) (Array.replicate n 0)

end Vive.Analysis.Backward
