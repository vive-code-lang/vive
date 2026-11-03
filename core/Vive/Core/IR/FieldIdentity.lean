-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Core.IR

/-- The declaring frame, field position and owning module of a branded slot. -/
structure FieldIdentity where
  frame : String
  index : Nat
  owner : String
  deriving Repr, Inhabited, DecidableEq

end Vive.Core.IR
