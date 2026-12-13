-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Core

/-- A declared requirement on an ordinary type parameter. -/
inductive TypeBound where
  | key | order | integer
  deriving BEq, DecidableEq, Repr, Inhabited

def TypeBound.ofName? : String → Option TypeBound
  | "key" => some .key
  | "ord" => some .order
  | "integer" => some .integer
  | _ => none

end Vive.Core
