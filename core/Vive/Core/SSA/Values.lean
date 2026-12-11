-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Names
import Std.Data.TreeMap.AdditionalOperations

/-! Sparse rows of reaching definitions, shared by the name reader and
    the checked graph. Unwritten inputs need no per-site entries. -/
namespace Vive.Core.SSA

/-- Only demanded scalar homes have entries at an instruction. -/
abbrev Values := Array (Std.TreeMap Nat Value)

@[inline] def Values.lookup (values : Values) (pc home : Nat) :=
  values[pc]?.bind fun row => row[home]?

@[inline] def Values.record (values : Values) (pc home : Nat) (v : Value) :=
  values.modify pc (·.insert home v)

@[inline] def valueIn (fixed : Array Bool) (row : Std.TreeMap Nat Value) (home : Nat) : Option Value :=
  if fixed[home]?.getD false then some (.input home) else row[home]?

end Vive.Core.SSA
