-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet.Basic
import Vive.Surface.NameSupply

namespace Vive.Surface.Export.Symbols

abbrev Policy := String → Bool

/-- A helper can keep its original spelling only when that name is
    available after assigning the public symbol. -/
@[inline] def verbatim (authored : Option (Std.HashSet String)) (publicName name : String) :=
  authored.any (!·.contains name) && name != publicName

/-- Reserve all imported names, the public symbol, and helper names
    which the emission policy keeps verbatim. -/
@[specialize] def reserved (keep : Policy) (imported : Std.HashSet String) (entry : String) (order : List String) :=
  order.foldl (fun used n => if keep n then used.insert n else used) (imported.insert entry)

structure Table where
  names : Std.HashMap String String
  occupied : Std.HashSet String
  serial : Nat

@[inline] def starting (keep : Policy) (imported : Std.HashSet String) (root entry : String) (order : List String) : Table :=
  ⟨({} : Std.HashMap String String).insert root entry,reserved keep imported entry order,1⟩

@[inline] def assign (keep : Policy) (root : String) (table : Table) (name : String) : Table :=
  if name == root || keep name then table
  else
    let (i,symbol) := NameSupply.first table.occupied.contains "surface_fn_" table.serial
    { names := table.names.insert name symbol, occupied := table.occupied.insert symbol, serial := i+1 }

@[specialize] def number (keep : Policy) (imported : Std.HashSet String) (root entry : String) (order : List String) :=
  order.foldl (assign keep root) (starting keep imported root entry order)

end Vive.Surface.Export.Symbols
