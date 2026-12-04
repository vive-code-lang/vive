-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Capture

/-! # Ordered map and set queries

`BTree.certify files root` checks every retained `btree_get_key_value`,
`btree_get`, `btree_set_get`, `btree_bound` and `btree_set_bound`,
and first and last readers for maps and sets in the selected graph. `Verified.found` recovers the selected worker,
its concrete key and payload types, its comparison procedure, and
the order granted to that key by the source declarations.

`Store` describes a strictly ordered sequence of complete key-value
pairs, each at a distinct live sparse slot. `Tree` relates this
sequence to the twenty-word nodes, separator ranks, leaf markers
and equally deep child regions. Named owners and the full original
sparse store stay in the map. The empty root may have no allocation.
`Valid` assumes that representation at the start of a query.

`Header.correct` proves the actual selected Reference call terminates
for every valid query and map, preserving the complete input values
and memory. An equality lookup returns the unique tied rank, borrowing
the original pair, payload or set member. A bound returns the closest
eligible rank in its requested direction. Any nonzero flag selects
exclusive or reverse behavior, respectively. If the requested rank
is absent the worker refuses with a vacant result. These statements
cover the last-key shortcut, linear scan, ancestor candidate retained
across descent and final sparse-slot projection.
`Edge.Header.correct` follows a single spine to the first or last
binding. `Verified.edge` recovers its public map or set reader.
The helpers preserve the whole map and memory while using a
one-based slot handle to borrow the exact resident. -/
