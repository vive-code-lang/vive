-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Directional
import ViveProofs.Libraries.Resident.Stable.Apply.Contract
import ViveProofs.Libraries.Resident.Stable.IndexPlan.Worker
import ViveProofs.Libraries.Resident.Stable.RunEnd.Worker
import ViveProofs.Libraries.Resident.Stable.RunIndices.Worker
import ViveProofs.Libraries.Resident.Stable.InPlace.Worker

/-! # Sorting and selecting a rank in a mutable slice

`Select.certify files root` checks every specialization of
`slice_select_nth_unstable` and `slice_select_nth_unstable_by`
in the selected graph. `Select.Certificate.workers` lists the
applicable workers. Each natural worker has a unique ordering
projection derived from the original declarations.

`Select.NaturalWorker.correct` gives a terminating Reference execution
for every representable rank and valid slice of typed residents.
Success places the requested rank between the lower and upper regions.
An invalid rank refuses with the original buffer. Exchanges permute
whole residents within the slice, preserving element identities, the
exterior, capacity and memory. Only owners in the ordering projection
need representable lengths.

`Select.byOrder` applies to a supplied read-only comparator satisfying
`Policy`. If comparison can refuse, the buffer may already have been
reordered. It still consists of the same complete residents. The range
proof covers endpoint scans, median-of-three decisions, the recursive
median-of-medians fallback and insertion. `Gather.Groups` records each
group and its median.

`Unstable.certify files root` checks both corresponding in-place sort
workers. `Unstable.NaturalWorker.correct` proves a terminating,
successful invocation and a sorted permutation. `Unstable.byOrder`
includes partial progress on refusal. The proof follows the initial
direction scan, sampling, reversal, limited insertion, introsort
and heap fallback.

The actual comparator call determines whether a refusal can reach
a cleanup branch. A total call needs a total reply. `directional?`
recognizes a configured comparison whose policy field selects the
declared order or its reverse. `Directional.select` and `.sort`
then discharge the comparator premise for every flag and typed key.

`Stable.Apply.correct` covers the cycle walk shared by stable and
cached-key slice sorting. Given a destination-to-source permutation,
each resident ends at its prescribed destination, and the plan
becomes the identity in the selected range. The bound of `4 + 19n`
Reference instructions includes the nested exchange workers. If the
plan orders keys with ties in source order, `Applied.stable` proves
that the resulting slice has the same stable order.

`Stable.IndexPlan.worker` checks the bottom-up plan on two scratch
buffers and a nonempty view. It starts with the identity map and
merges adjacent runs, choosing the left index when keys tie. On
success it produces a permutation ordered by key and original
position. It preserves the residents, policy, scratch allocation
identities and memory on both outcomes. The comparator must give
the exact three-way code, or a permitted refusal. `Stable.natural`
discharges that premise for the declared structural order.

`Stable.RunEnd.worker` finds a maximal nondecreasing or strictly
decreasing natural run. A tie ends a descending run. The positions
written by `Stable.RunIndices.worker` enumerate the original run
forward or backward, and `Filling.full` gives their stable order.

`Stable.InPlace.worker` proves termination and sortedness of the
allocation-free fallback on a nonempty window. Binary lower and
upper bounds choose cuts such that each rotation moves residents
across strictly unequal keys. `Splice.worker` composes recursive
merges and `Motion.positions` identifies an original position for
every resident. Equal keys retain their relative order, including
when a later comparison refuses. Both outcomes preserve memory.

These results start at the selected worker's serial Reference frame. -/
