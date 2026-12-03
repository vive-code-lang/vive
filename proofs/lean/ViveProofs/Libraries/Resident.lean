-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Select.Contract

/-! # Selecting a rank in a mutable slice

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
group and its median. The boundary is the selected worker's call frame. -/
