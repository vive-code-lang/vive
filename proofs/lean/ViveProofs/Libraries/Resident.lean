-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Directional
import ViveProofs.Libraries.Resident.Stable.Contract
import ViveProofs.Libraries.Resident.KeySort
import ViveProofs.Libraries.Resident.Cached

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

`Stable.certify files root` checks the selected `slice_sort` and
`slice_sort_by` specializations. `Stable.NaturalWorker.correct`
proves successful termination and a sorted permutation whose ties
keep their original order, for every allocation policy. It has the
same typed window and key requirements as the unstable sort.
`Stable.byOrder` uses an exact three-way read-only comparator;
on a permitted refusal the complete residents still form a
permutation with ties in their original order.

The proof follows maximal natural runs, the two-run shortcut and
bottom-up index planning. `Stable.Apply.correct` applies any
destination-to-source permutation within `4 + 19n` Reference
instructions including nested exchanges. The allocation-free
`Stable.InPlace.worker` uses lower and upper bounds so rotations
cross strictly unequal keys. The public worker takes this fallback
for short mixed runs or a scratch allocation refusal. A comparator
refusal on the planned path preserves the original array. The
exact `Scratch.Path.after` accounts for each attempt, issued
identity and release. Held capacity is restored on every return.

These results start at the selected worker's serial Reference frame. -/
