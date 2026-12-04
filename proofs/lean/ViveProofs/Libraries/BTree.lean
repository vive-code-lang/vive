-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Capture

/-! # Ordered map and set queries

`BTree.certify files root` checks every retained `btree_get_key_value`,
`btree_get`, `btree_set_get`, `btree_bound` and `btree_set_bound`,
first and last readers for maps and sets, directional cursors and shared map ranges in the selected graph. `Verified.found` recovers the worker,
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
one-based slot handle to borrow the exact resident.

`Verified.cursor` recovers the six directional readers.
`Cursor.Open.start` and `Cursor.Open.seek` begin at an endpoint or
the first eligible key in the chosen direction. Opening a nonempty
tree requests two words per level. The grant receipt records success
or refusal by the actual allocation policy. `Cursor.history` gives
the exact resident pair borrowed on each call to `btree_read_next`,
including calls after exhaustion. The cut saturates at the edge,
every successful call visits a distinct rank, and traversal preserves
the complete map, allocation identity and memory. `Cursor.Peek.worker`
observes the next pair while preserving the cursor itself.
`Cursor.Clone.worker` describes the independent copy of the live
stack prefix and the unchanged original on both exits. An exhausted
clone and `Cursor.Empty.worker` create an empty forward reader
without a capacity request.

`Verified.range_` recovers the seven shared range workers. Their
two cuts define a half-open interval of resident ranks.
`Range.Window.contains` identifies its elements with the requested
lower and upper key tests, treating any nonzero strictness flag as
exclusive. `Range.Both.worker` admits reversed or doubly excluded
equal bounds exactly on an empty tree. Other bounds require both
path grants. Refusal on the second grant retires the first path.
`Range.One.worker` and `Range.All.worker` cover open ends.
`Range.history` handles any order of calls to both endpoints.
`Range.Interval.partition`, `.once` and `.complete` give the
remaining interval and exactly-once visits through exhaustion.
`Range.Clone.worker` copies both live paths with the same staged
grant behavior. Exhausted clones use two empty paths. -/
