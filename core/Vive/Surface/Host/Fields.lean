-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Basic
import Vive.Surface.Types.Basic

namespace Vive.Surface.Host

/-- The public catalog keeps declaration order. Expression checking and
    emission share a name index for each selected record. -/
abbrev Schemas := Std.HashMap String (Array (String × Ty))

/-- The correspondence reader uses field order for native ordinals. Every
    name query must return the type at its first matching ordinal. -/
structure Schema where
  ordered : Array (String × Ty)
  byName : Thunk (Std.HashMap String Ty)
  agrees : ∀ name, byName.get[name]? = (ordered.find? (·.1 == name)).map Prod.snd

abbrev FieldIndex := Std.HashMap String Schema

def FieldIndex.member (index : FieldIndex) (record member : String) : Except String Ty := do
  let some fields := index[record]? | throw s!"missing checked host schema for {record}"
  let some ty := fields.byName.get[member]? | throw s!"unknown host field {record}.{member}"
  return ty

end Vive.Surface.Host
