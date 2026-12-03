-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.SearchWindow

/-!
# Functional specifications of authored libraries

For S-LIBRARY-044, `Vive.Core.Reference.Library.Search.Side.position`
specifies each insertion index by a linear scan. `Search.member_iff` describes
the half-open interval containing all equal words in a sorted span.
`Search.kernel?` checks the actual allocated binary search loop.
`Search.Kernel.executes` proves its result and a logarithmic instruction bound.

`ViveProofs.Libraries.Search.certify` takes a captured Surface client
and its supplied Core library. It checks the public type, variant order,
payloads and the selected call chain. `Certificate.search` proves the
result and termination for both the expanded source and the linked
Reference runner. `Search.certifyWindow` covers clients that select a
half-open child span, including guard-only refusal on invalid endpoints.
See `checks/Libraries.lean` for the four public queries and the imported
policy's windowed search.
-/
