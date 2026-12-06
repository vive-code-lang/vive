-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result
import Vive.Core.DebugInfo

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
  slotRestore : Bool := true
  elementCheck : Bool := true
  deriveFolds : Bool := true
  loopLowering : Bool := true
  /-- Retain the bounds evidence for this worker at the planning boundary. -/
  observeBounds : Option String := none
  debugInfo : Option DebugInfo := none

/-- Keep calls and ordinary checked instructions available for stepping.
    Optimized debug builds keep the caller's pass selection. -/
def Options.withDebug (o : Options) (info : DebugInfo) : Options :=
  if info.stepping then
    {o with debugInfo := some info, borrows := false, constants := false, accesses := false,
            contexts := false, variants := false, differenceBounds := false, wordGuards := false,
            slotRestore := false, elementCheck := false, deriveFolds := false, loopLowering := false}
  else {o with debugInfo := some info}

def Options.disable (o : Options) : String → Result Options
  | "borrows" => pure {o with borrows := false}
  | "constants" => pure {o with constants := false}
  | "accesses" => pure {o with accesses := false}
  | "contexts" => pure {o with contexts := false}
  | "variants" => pure {o with variants := false}
  | "difference-bounds" => pure {o with differenceBounds := false}
  | "derived-folds" => pure {o with deriveFolds := false}
  | "word-guards" => pure {o with wordGuards := false}
  | "slot-restore" => pure {o with slotRestore := false}
  | "element-check" => pure {o with elementCheck := false}
  | "loop-lowering" => pure {o with loopLowering := false}
  | other => throw s!"unknown optional pass '{other}' (borrows, constants, accesses, contexts, variants, difference-bounds, word-guards, slot-restore, element-check, derived-folds, loop-lowering)"

end Vive.Core.Optimizer
