-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result

namespace Vive.Core.Optimizer

/-- Optional passes with checked fallback paths. -/
structure Options where
  borrows : Bool := true
  constants : Bool := true
  accesses : Bool := true
  contexts : Bool := true
  variants : Bool := true
  differenceBounds : Bool := true
  wordGuards : Bool := true
  deriveFolds : Bool := true
  loopLowering : Bool := true
  /-- Retain the bounds evidence for this worker at the planning boundary. -/
  observeBounds : Option String := none

def Options.disable (o : Options) : String → Result Options
  | "borrows" => pure {o with borrows := false}
  | "constants" => pure {o with constants := false}
  | "accesses" => pure {o with accesses := false}
  | "contexts" => pure {o with contexts := false}
  | "variants" => pure {o with variants := false}
  | "difference-bounds" => pure {o with differenceBounds := false}
  | "derived-folds" => pure {o with deriveFolds := false}
  | "word-guards" => pure {o with wordGuards := false}
  | "loop-lowering" => pure {o with loopLowering := false}
  | other => throw s!"unknown optional pass '{other}' (borrows, constants, accesses, contexts, variants, difference-bounds, word-guards, derived-folds, loop-lowering)"

end Vive.Core.Optimizer
