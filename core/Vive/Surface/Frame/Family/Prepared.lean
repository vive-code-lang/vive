-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Declarations

namespace Vive.Surface.Frame.FamilyPass

structure Prepared where
  families : TemplateScope
  hidden : Std.HashSet Nat
  expanded : Bool
  rows : Array ExpandedRow
  books : DeclarationFamily.BookSource

end Vive.Surface.Frame.FamilyPass
