-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-- Find the separator from the end so earlier separators remain in the prefix. -/
@[inline] def Vive.splitAtLast? (s : String) (sep : Char) : Option (String × String) := do
  let pos ← s.revPosOf sep
  return (s.extract 0 pos, s.extract (pos + sep) s.endPos)

namespace Vive.Identifier

/-- Remove one delimiter at either end with a single UTF-8 copy. -/
@[inline] def inside (s : String) := s.extract (s.next 0) (s.prev s.endPos)

/-- Split a member from its qualifier at the last dot. The qualifier
    can include a package version, a slash or a dotted module name. -/
@[inline] def qualified (s : String) : Option (String × String) := splitAtLast? s '.'

/-- Default import alias or unqualified member spelling. -/
def short (s : String) : String := (qualified s).elim s Prod.snd

end Vive.Identifier
