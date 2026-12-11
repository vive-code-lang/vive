-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

namespace Vive.Identifier

/-- Split a member from its qualifier at the last dot. The qualifier
    can include a package version, a slash or a dotted module name. -/
@[inline] def qualified (s : String) : Option (String × String) := do
  let dot ← s.revPosOf '.'
  return (s.extract 0 dot, s.extract (dot + '.') s.endPos)

/-- Default import alias or unqualified member spelling. -/
def short (s : String) : String := (qualified s).elim s Prod.snd

end Vive.Identifier
