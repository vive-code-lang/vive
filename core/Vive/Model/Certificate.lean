-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.FrameCalls
import Vive.Language.Check
import Vive.Frontend.Names

namespace Vive.Model

/-- The scheduler checker certifies a projection of the Core graph.
    Its executable image erases block contexts from that same model. -/
structure Certificate (rules : Language.Rules T Op Cut) where
  symbols : Array FrameCalls.Proc
  cold : Array Bool
  core : Language.Program T Op Cut
  admitted : Language.check rules core = true

abbrev Certificate.image {rules : Language.Rules T Op Cut} (p : Certificate rules) : Language.Image Op Cut := Language.erase p.core

def Certificate.names (p : Certificate rules) : List String := p.symbols.toList.map (·.name)

/-- A host can initialize vacant scratch but cannot forge a library receiver
    or project a private field through the raw argument/result registers. -/
def Certificate.checkHostEntry (p : Certificate rules) (id rawSlots : Nat) : Frontend.Result Unit := do
  let some sym := p.symbols[id]? | throw "missing entry procedure"
  if sym.isPrivate then throw s!"private procedure '{sym.name}' is not a host entry"
  if (sym.slots.take rawSlots).any (·.brand.isSome) then
    throw s!"'{sym.name}': host arguments and results must be raw slots; wrap the frame in a public procedure"

end Vive.Model
