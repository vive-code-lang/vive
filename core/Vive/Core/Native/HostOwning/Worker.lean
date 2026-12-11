-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Capabilities
import Vive.Core.Native.Lowering
import Vive.Core.Native.ProviderSymbols

namespace Vive.Core.Native

/-- Shared checked worker emission for the separately admitted owning profile.
    The wrapper supplies its distinct entry-status protocol. -/
def Lowering.owningUnit (l : Lowering) (symbol wrapper : String) : Result String := do
  let p := l.graph
  Capabilities.checkCallable p
  unless l.faulty.isEmpty do throw "owning worker rejects reachable Fault"
  if p.procs.any Parallel.hasGate then throw "owning export requires host cancellation custody for parallel workers"
  if !l.layout.allocators.isEmpty || p.procs.any (·.decl.nativeLeaf.isSome) then throw "owning worker rejects foreign leaves"
  if l.entryFP then throw "owning worker rejects reachable floating arithmetic requiring environment admission"
  discard <| checkForeignSymbols l symbol
  let header := (if l.frames.runtime then ["#include \"vive_frame.h\""] else []) ++ ["#include \"own_layout.h\""]
  return String.intercalate "\n\n" (header ++ l.wordHelpers ++ (← l.definitions) ++ [wrapper])

end Vive.Core.Native
