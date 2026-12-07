-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Render

namespace Vive.Surface.Frame.FamilyPass

structure Prepared where
  families : DeclarationFamilies
  hidden : Std.HashSet Nat
  expanded : Bool
  rows : Array ExpandedRow
  books : DeclarationFamily.BookSource

end Vive.Surface.Frame.FamilyPass
