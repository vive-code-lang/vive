-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Core.IR

/-- The declaring frame, field position and owning module of a branded slot. -/
structure FieldIdentity where
  frame : String
  index : Nat
  owner : String
  deriving Repr, Inhabited, DecidableEq

/-- Changing either side of a field identity requires the original caller
    to own every frame involved, before any generated adaptation. -/
def FieldIdentity.compatible (origin : String) (actual formal : Option FieldIdentity) : Bool :=
  actual == formal || actual.all (·.owner == origin) && formal.all (·.owner == origin)

end Vive.Core.IR
