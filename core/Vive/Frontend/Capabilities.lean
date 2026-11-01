-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Std.Primitives
import Vive.Source.Signature

namespace Vive.Frontend

/-- Protocol grants occupy a separate part of the same procedure frame as
    its named slots. Their transitions use the linked libraries' own rules. -/
structure Capabilities where
  entry : Standard.Ctx := (([], {}), none, none)
  yes : Standard.Ctx := (([], {}), none, none)
  no : Standard.Ctx := (([], {}), none, none)
  deriving Repr

instance : Inhabited Capabilities := ⟨{}⟩

def Capabilities.used (c : Capabilities) := [c.entry, c.yes, c.no].any fun s =>
  s.1.2.tx || s.1.2.rx || s.2.1.isSome || s.2.2.isSome

def Capabilities.parse (imports : List Std.Library) (s : Source.Signature) : Result Capabilities := do
  let markers := fun (ws : List String) => ws.filter (·.startsWith "@")
  let input := markers (s.entry.map (·.entryToken))
  let yes := markers (s.exitFields s.ok)
  let no := markers (s.exitFields s.err)
  if input.isEmpty && yes.isEmpty && no.isEmpty then return {}
  let nonempty := fun (xs : List String) => if xs.isEmpty then ["-"] else xs
  let sig ← (Std.Primitives.resolver imports).signature ⟨nonempty input, nonempty yes, nonempty no⟩
  return ⟨sig.entry, sig.exits.1, sig.exits.2⟩

end Vive.Frontend
