-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier

namespace Vive.Source

/-- Path and package imports share the physical grammar for a qualifier. -/
def qualifierError? (alias : String) : Option String :=
  if Identifier.valid alias true then none
  else some s!"invalid import qualifier '{alias}'. Use one identifier after 'as'."

def privateMemberMessage (kind name location : String)
    (remedy := "Expose a public wrapper in the declaring module.") : String :=
  s!"{kind} '{name}' is private to its module (declared at {location}). {remedy}"

def ambiguousPeerMessage (name : String) :=
  s!"ambiguous private procedure '{name}' granted by multiple imported files"

end Vive.Source
