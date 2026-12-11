-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Certification

/-- The first obligation a reader could not establish. A procedure-level
    failure has no instruction address. -/
structure Failure where
  procedure : String
  pc : Option Nat
  reason : String
  deriving Repr, Inhabited

abbrev Result := Except Failure

end Vive.Certification
