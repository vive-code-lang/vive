-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Capture

/-! # Cached keys and settlement

`Cached.certify files root` checks retained specializations of
`slice_sort_by_cached_key`, `slice_sort_by_cached_key_with_settlement`
and `slice_sort_by_cached_word_key`. `Header.correct` starts at
the actual Reference worker. It takes a valid resident window and
a terminating projection method. Each call preserves the policy
and the borrowed resident. Its relation can describe arbitrary
changes to memory, including allocation of an owned key. Returned
keys satisfy the declared structural ordering projection.

`Outcome` gives an exact history. A window of at most one element
returns at once. Otherwise the worker requests storage for the
keys. `Reads` records each projection in source order, stopping
at the first refusal. The planner distinguishes a monotone run
from a mixed run, with complete scratch accounting. Its ordering
uses the actual returned keys. `Outcome.projected` gives the
stable index map and the original position of every resident.
When projection reflects a fixed order on residents,
`Outcome.stable` gives that order directly.

With a supplied settlement method, each invocation consumes its
key on both ordinary exits and preserves the policy. `Replies`
records one call per acquired key in reverse order, including
after a refusal. `Replies.calls` pairs each key with its exact
response. The worker moves residents after all these responses
succeed. `Outcome.untouched` covers every projection, allocation
and settlement refusal, and `Outcome.values` accounts for all
complete residents on both exits.

`Planner.Computed` identifies the strategy selected by the worker.
A monotone run needs an empty owner. The general merge planner
requests two arrays of n indices for mixed keys. `WordPlanner.worker`
examines the first two maximal runs of unsigned keys. If these cover
all n residents, it merges the runs stably into n indices. Further
runs trigger `Radix.Worker.worker`, which requests one `2*n+256`
word owner if that size is representable. It processes the eight bytes
from least to most significant. `Radix.skip_iff` characterizes the
test for a constant digit. In each other pass the histogram, cumulative
counts and scatter write exactly one index at every destination,
preserving the previous order among equal digits. The final plan
orders complete words with the source index breaking ties. The
word-specific convenience entry satisfies the same public contract
through `Forward.correct`. -/
