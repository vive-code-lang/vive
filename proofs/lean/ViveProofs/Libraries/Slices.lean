-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.Inventory

/-! # Shared slices and searches

`Slices.certify files root` checks each retained specialization of
the basic slice, comparison, matching and ordered search libraries.
`inventory?` compares the original public declaration order for
`slice.vive`, `slice_compare.vive`, `slice_match.vive` or `slice_search.vive` with the
corresponding operations. `Inventory.specialized` connects each
retained instance to the contract of its public name.
`Certificate.inventory` lists the applicable procedures and
`Certificate.contract` gives the signature and operation's laws.

`Basic.contract` describes each item or subrange as an exact view of
the input's initialized storage. Element lookup, either endpoint,
the two kinds of split, vector and sub-slice construction have their
out-of-bounds outcomes. Splitting at either boundary keeps both
original descriptors, including the empty region. Element reads and
splits use the same `Collection.Sequence` decision trees as the
authored library. The region constructors admit either a vector
reference or a slice as the source.

For a declared key, `Match.contract` decides sequence equality, membership, prefix,
suffix and sortedness. Stripping returns the corresponding anchored
remainder exactly when the edge matches. Both descriptors can use
overlapping intervals of the same array. Word comparison relates
the two selected regions of initialized words. Structural comparison
uses exactly the fields selected by the declared key, whose inspected
owners need word-sized lengths.

`Bounds.Answer.partition` identifies each lower or upper bound with
the ordered prefix it skips. `Binary.Answer.member_iff` and `.first`
give the first matching key or its insertion index under sortedness.
All operations terminate in the serial Reference engine and preserve
the input descriptors and memory. The original range is in bounds
and its length is representable. -/
