-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Grants
import Vive.Std.Primitives
import Vive.Source.Signature.Types

namespace Vive.Frontend

def parseCapabilities (imports : List Std.Library) (s : Source.Signature) : Result Core.IR.CapabilityFrame := do
  let markers := fun (ws : List String) => ws.filter (·.startsWith "@")
  let input := markers (s.entry.map (·.entryToken))
  let yes := markers (s.ok.tokens s.entry)
  let no := markers (s.err.tokens s.entry)
  if input.isEmpty && yes.isEmpty && no.isEmpty then return {}
  let grant := Std.Primitives.grants imports
  return ⟨← grant input, ← grant yes, ← grant no⟩

end Vive.Frontend
