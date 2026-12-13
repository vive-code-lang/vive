-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Membership
import Vive.Core.Native.Module

namespace Vive.Core.Native.HostABI

/-- Bank setup and its optional leading argument must agree on every entry. -/
def bankFrame (banked : Bool) (n : Nat) : List String × List String :=
  if !banked then ([],[]) else
  let banks := if n == 0 then "NULL" else "(struct vive_row *[]){" ++
    String.intercalate ", " ((List.range n).map fun i => s!"&rows[{i}]") ++ "}"
  ([s!"  struct vive_row rows[{max 1 n}];",s!"  vv_rt_init(rows, {n});"], [banks])

/-- All host entries place the bank before the worker's formal parameters.
    The checked input plan determines which arguments travel by value. -/
@[inline] def workerInvocation (m : Module) (name : String) (bankArgs : List String)
    (formals : List α) (index : α → Nat) (actual : α → Bool → String) : String :=
  let slots := Analysis.withMembers formals.length (m.inputs.getD name []) fun byValue =>
    formals.map fun a => actual a (byValue (index a))
  m.symbol name ++ "(" ++ String.intercalate ", " (bankArgs ++ slots) ++ ")"

end Vive.Core.Native.HostABI
