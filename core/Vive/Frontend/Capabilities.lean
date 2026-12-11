-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Grants
import Vive.Std.Primitives
import Vive.Source.Signature.Types

namespace Vive.Frontend

/-- A type or loan annotation cannot change the leading @. Format
    just the marked fields when inheriting an exit's grants. -/
def parseCapabilities (imports : List Std.Library) (s : Source.Signature) : Result Core.IR.CapabilityFrame := do
  let markers := fun (ws : List String) => ws.filter (·.startsWith "@")
  let entry := s.entry.filter marked
  let input := entry.map (·.entryToken)
  let yes := markers (s.ok.tokens entry)
  let no := markers (s.err.tokens entry)
  if input.isEmpty && yes.isEmpty && no.isEmpty then return {}
  let grant := Std.Primitives.grants imports
  return ⟨← grant input, ← grant yes, ← grant no⟩
where
  marked : Source.Field → Bool
    | .slot f => f.name.startsWith "@"
    | .group w | .capability w => w.startsWith "@"

end Vive.Frontend
