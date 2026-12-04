-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Contract

/-! # Stable sorting of vectors by a key field

`KeySort.certify files root` checks every selected specialization
of the three public operations in `core/std/stable_sort.vive`.
`Header.correct` links the declared element and key types to each
actual Reference call. The vector contains initialized key-value
products with representable length. The key uses its declared
ordering projection, including any owned sequences. Payloads
can carry owners and need no comparison operation.

`Direction.Matches` identifies nondecreasing keys, strictly
decreasing keys, or a mix. `Planning.Answer` describes a sorted
permutation of original indices with exact tie order, preserving
the vector and recording each scratch allocation. An empty plan
gets a fresh identity with no storage. A singleton needs one
allocation and larger permutations need two. `Reservation.accepted`
characterizes success under the run policy.

`Sorting.Outcome.already` proves that a sorted vector returns
with the original data and memory. Otherwise the worker uses the
plan. Success gives a stable permutation of complete key-value
pairs. Allocation refusal preserves their original order and
values. `Outcome.capacity` proves that both exits restore held
capacity. The cycle walk inside `Install.vector` takes at most
`3 + 13n` instructions, including the direct buffer swaps. -/
