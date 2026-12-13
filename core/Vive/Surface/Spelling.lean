-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Targets
import Vive.Surface.Token

namespace Vive.Surface

/-- Match semantic labels first. Quote the parts only when emitting source. -/
def spellPlace (name : String) : String :=
  if validName name then name else ".".intercalate ((name.splitOn ".").map spellName)

/-- A concrete specialization already carries its type arguments. -/
def spellTarget (target : String) : String :=
  if !target.contains '<' then spellPlace target else
    let base := Source.Targets.name target
    spellPlace base ++ target.drop base.length

end Vive.Surface
