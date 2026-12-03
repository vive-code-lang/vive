-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Search.Kernel

/-!
# Functional specifications of authored libraries

For S-LIBRARY-044, `Vive.Core.Reference.Library.Search.Side.position`
specifies each insertion index by a linear scan. `Search.member_iff` describes
the half-open interval containing all equal words in a sorted span.
`Search.kernel?` checks the actual allocated binary search loop.
`Search.Kernel.executes` proves its result and a logarithmic instruction bound.
-/
