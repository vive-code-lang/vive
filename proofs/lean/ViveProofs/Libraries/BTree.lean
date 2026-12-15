-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Capture
import ViveProofs.Libraries.BTree.Into.Capture
import ViveProofs.Libraries.BTree.Insert.Initial
import ViveProofs.Libraries.BTree.Insert.Reuse
import ViveProofs.Libraries.BTree.Repack.Stock
import ViveProofs.Libraries.BTree.Append.Stock
import ViveProofs.Libraries.BTree.Mutable.Stock
import ViveProofs.Libraries.BTree.Retain.Finish.Stock

/-! # Ordered map and set operations

`BTree.certify files root` checks every retained `btree_get_key_value`,
`btree_get`, `btree_copy`, `btree_set_get`, `btree_bound` and `btree_set_bound`,
first and last readers for maps and sets, cursors, shared ranges,
iterators, filters, append, split, insertion, erasure and tickets in the selected graph.
`Verified.found` recovers the worker,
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
the original pair, payload or set member. `btree_copy` returns the
payload by value when its type permits copying. A bound returns the closest
eligible rank in its requested direction. Any nonzero flag selects
exclusive or reverse behavior, respectively. If the requested rank
is absent the worker refuses with a vacant result. These statements
cover the last-key shortcut, linear scan, ancestor candidate retained
across descent and final sparse-slot projection.
`Edge.Header.correct` follows a single spine to the first or last
binding. `Verified.edge` recovers its public map or set reader.
The helpers preserve the whole map and memory while using a
one-based slot handle to borrow the exact resident.

`Verified.cursor` recovers the six shared directional readers.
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
grant behavior. Exhausted clones use two empty paths.

The shared set range projects each key from its resident pair.
`Verified.shared` also covers map and set iterators, borrowed key
and value projections. `Shared.history` proves that any sequence of
front and back reads preserves the original tree and both path
allocations. The count always equals the unread rank interval's
length. Every form supports cloning with the same two possible
allocation denials as its inner range. When the range is exhausted,
cloning uses empty paths and advancing leaves it exhausted.

For subset, superset and disjointness, `Relations.Test.correct`
relates the returned word to membership under the declared key
order. Each input assumes a balanced tree with the same structural
projection. The proof covers size and endpoint shortcuts. When
these are inconclusive, the smaller tree uses one traversal and
repeated lookups if its size is at most one sixteenth of the other
tree’s size. Otherwise two ordered cursors merge the streams.
`Decide.Plan` records the exact choice and `Bill` the requested
widths, refusals and reverse-order release of the acquired paths.
Both input sets are retained on every outcome.

The same two-tree model covers union, intersection, difference
and symmetric difference. `Algebra.Create.Public.worker` gives
the chosen cursor's allocation receipts and exact initial set.
`Algebra.selected` runs the selected next worker through exhaustion.
It enumerates original residents in strictly ascending order, once
per equivalence class, including skewed searches and endpoint-only
overlap. `Algebra.Hint.worker` returns bounds enclosing the number
of remaining keys. Their natural values fit when the sum of the two
original sizes fits a word. `Algebra.Clone.worker` preserves the
original and produces an independent cursor with the same remaining
set and bounds. Refusal of its second grant retires the first path.

For an owned tree and candidate, `Entry.Ticket.recover` returns
the candidate and resident payload on a hit. The occupied ticket
retains the original key and its vacant slot. On a miss, the vacant
ticket owns the original tree and candidate, with the insertion
node and position at its lower-bound rank. `Ticket.Ordinary.worker`
also disposes of the candidate on a hit. Closing an occupied
ticket restores its key and the supplied value into the original
slot. `Entry.Replace.valid` proves the resulting tree has the
same ordered shape, and `Entry.Replace.at_` identifies the sole
replaced payload. Closing a vacant ticket returns its tree and
candidate intact. `Field.worker` borrows the original key from an
occupied ticket or the candidate from a vacant ticket.
`Ticket.Exchange.worker` substitutes the equal candidate for the
resident key in its original slot, returning the displaced key and
preserving the payload. A miss returns a vacant ticket.

`Verified.visit` and `Verified.setVisit` recover the owning cursors.
`Mutable.Cursor.Start.worker` and `.Seek.worker` position an owned path
at the endpoint or key cut. Refusal returns the map. For any number of
steps, `Mutable.Cursor.history` proves that each successful call lends
the original payload at `Cursor.rankAt`, retaining its key and slot.
Each matching close installs the requested value. On exhaustion the
cursor stays intact. `Mutable.Cursor.Set.history` restores the whole
set after every visit when its private payloads are zero.

`Mutable.Open` describes both path allocations for the whole tree or
a bounded interval. Refusal returns the map. `Mutable.history` gives
the original value for each rank in `Range.Interval.selected`, for
any sequence of front and back calls with a close after each visit.
`Mutable.Changes` specifies the requested values at precisely those
ranks and the original values at all others, with the same keys and
slots. The tree stays valid and both path allocations persist. The
stored count includes ranks outside the initial bounds. For a full
iterator it counts exactly the unread values. Closing the iterator
releases both paths and returns the current map.

`Into.certify` checks the selected ownership and capacity operations.
`Into.Drop.map` accounts for the complete disposal of a map or set.
The reference machine releases the links, then sparse slots in
reverse index order, then the nodes. `Into.Empty.map` returns a
nonempty map untouched. On an empty map it releases both allocations
and the vacant slot capacity.
`Vacancy.Init.worker` derives the ordered tree receipt from the
counted `Collection.Construction.Tree.init` plan. The reader proves
that adding three to the shifted reserve cannot overflow. The receipt
gives the reserve size, checked node capacity,
three allocation decisions, precise rollback and the valid empty
tree on success. `Into.Open.worker` turns the original map into a
consuming iterator without allocation. The two traversal stacks
share its original free-slot links in disjoint halves. Their
capacity premise follows from the reserved link length and the
degree-five occupancy bound in `Into.Fits.of_reserve`.

`Into.unread` identifies the original pairs still owned after any
sequence of calls to `btree_into_next` and `btree_into_next_back`.
Each successful call leaves its original slot vacant and transfers
that exact pair. The length counts the remaining residents.
`Into.Empty.worker` and `Into.Reuse.worker` require exhaustion and
preserve the iterator on refusal. Empty reuse restores a valid map
in the same allocations, with a root at slot 20 if backed by a
node buffer of at least 40 words. `Into.Drop.worker` disposes of
each remaining key before its value, in ascending rank order, then
releases the original storage. `Into.Clear.worker` installs a
fresh unallocated tree. `Into.ClearReuse.worker` keeps the
allocations and resets the empty root.

`Verified.retain` covers the map and set filter constructors and
their read-only visits. `Retain.opening` starts before rank zero
with an empty survivor chain, or returns the input on allocation
refusal. Over any prefix, `Retain.readHistory` steps through the
original slots in order, borrows each key and runs the selected
keep or remove. Removal transfers the original pair or set key.
It links the hole to the free list. Keeping links the untouched
pair to the previous survivor. `Retain.Prefix.scanned` describes
every slot and the live count after the prefix, including the
untouched suffix. Each visit needs link space for the original
slots and preserves memory. Exhaustion returns the original scan.
`Verified.filterEdit` also covers the map's editable visits.
They transfer the original value and hold the key with its vacant
slot. Keeping restores the key with the supplied value. Removing
returns the key and links the hole. `Retain.Edit.mixed` allows
read-only and editable visits in any order on the same scan.
`Verified.filterFinish` covers both finishes, including stopping
at any earlier cut. They keep every unvisited pair. Without a
removal they keep the index. Otherwise they link the remaining
slots and rebuild the index from the full survivor chain.
`Retain.Finish.Enough.of_reserve` derives the needed space
from the original sparse capacity and arena reservations.
`Retain.Finish.Outcome` gives the valid ordered collection,
the exact live count, keys, values and holes, and the free link
at each removal. Both finishes release the path and preserve
the node and link allocations.

`Repack.worker` verifies the internal index rebuild for an
ordered store of n entries in dense slot order or a backward
chain of exactly those slots. It needs at least 40 + 5n node
words and a word-sized arena. The result is a degree-five tree
over the input store, rooted at 20, with a twenty-word-aligned
end at most 40 + 5n. The worker preserves the node allocation,
words outside the constructed tree, links and memory. The
proof accounts for the final digit comparison, balanced child
sizes, pending separators and each resumed child. Every
allocated page occurs exactly once between word 20 and the new
end. Recording the new root and end, clearing the spare list
and retaining the insertion reserve establishes the page
precondition for subsequent insertions (`Repack.Built.stock`).

`Verified.splitOff` covers both map and set partitioning.
For a ready query and `Insert.Available` tree, `Divide.split`
returns two trees with the same allocation invariant. Keys
strictly below the query stay in the receiver. All others,
including a key tied with the query, belong to the output.
`Divide.Outcome.bindings` identifies both sequences in their
original order. `Divide.Outcome.border` relates them to the query.

A lower-bound search counts complete subtrees on one side of
its path. The smaller side moves into dense slots. If the sides
tie in a nonempty tree, the lower side moves. Every other pair
keeps its original sparse address. An empty side needs zero
capacity. A nonempty side reserves at least four slots. A
refusal leaves the receiver untouched and the output absent
with no extra elements held. After allocation the proof covers
both repeated endpoint collection and the bulk walk, which
uses the new node storage for its spine, rebuilds both indexes
and recycles the old slot addresses.

`Verified.append` gives map and set append on trees with the
same key order, space for the consuming paths and a reusable
second arena. `Append.Outcome.bindings` identifies every result
pair. All second pairs survive, even on ties between differently
represented keys. Each first pair survives exactly when the
second input has no equivalent key. The second tree is empty.
An empty input needs no allocation. Otherwise, the checked sum
and reservation precede the first transfer. On overflow or refusal
both inputs are intact. `Append.History` records each displaced
first pair's release. A successful merge then releases the first
arenas, recycles the second and builds the index from dense slots.
Splitting a tree remains a separate obligation.

`Verified.insert` and `Insert.insert` cover both try-insert
and insert-if-absent methods, map put and vacant insertion,
and set replacement. `Insert.Map.Outcome.bindings` identifies
the new pair at the cut and every survivor at its original
sparse address. On a tie, try-insert returns both inputs.
Insert-if-absent releases them and returns zero. Map put keeps
the resident key and disposes of the old value and candidate
key. Set replacement returns the original key and stores the
candidate. `Insert.Vacant.recover` follows the owning ticket
to its leaf. A retry after refusal starts with a cleared address.

The internal `Insert.worker` finds a resident or an exact
leaf insertion point. `Insert.Available` accounts for sparse
slots and allocated pages, including the recycled stacks.
`Insert.initial` establishes it on allocation. Successful erasure
and a rebalanced miss preserve it via `Available.taken` and
`Available.missed`. Value edits through a mutable cursor or
iterator preserve it too. `Retain.Finish.Outcome.available`
accounts for the free list even when filtering stops early.
`Append.Outcome.available` restores the invariant on both
trees, including the reused empty tree. `Into.Reuse.available`
covers resetting the storage of an exhausted consuming iterator.

At capacity a hit preserves the tree and uses no allocation. A
miss requests node, link and sparse storage in order. A refusal
keeps every binding and any earlier growth. This includes the
empty tree before its first root exists. `Insert.Selection`
restores the invariant and records any splits on descent, even
when the search finds a duplicate.

`Pages.Split.split` raises a full child's fifth handle into a
non-full parent. Its children hold four handles each and keep
all five edges if internal. `Pages.Pool` tracks live pages and
recycled addresses. Given the SDK node reservation, the four-key
minimum outside the root ensures that a page is available. The
worker preserves the handle sequence and reference memory.

`Pages.Merge.merge` verifies the internal separator merge
over aligned, disjoint degree-five pages. `Pages.Neighbors.find`
exposes adjacent subtrees at any separator. If each holds four
keys, the left page gains the separator and all four right keys.
The right page joins the free list. The parent loses one key and
may be left with a single child. The in-order handles, the balance
of the subtrees, unrelated pages and reference memory are preserved.
`Pages.Prepare.worker` checks both rotations as well as the
merge and direct descent. The chosen child holds at least five
keys. Its rank interval covers the entire selected interval of
the original child, even when a left merge changes its address.
The first and last edges retain their positions at the ends.

`Verified.pop` and `Pop.pop` cover both endpoints of maps
and sets. `Pages.Indexed` adds page separation, alignment
and a writable free link at each sparse slot. `Placed.valid`
recovers the ordered reader invariant. Empty trees refuse
unchanged. Otherwise the worker transfers the original first or
last pair (only its key for sets), shrinks an empty internal root
and puts the vacated slot on the free list. `Pages.Taken`
preserves the other bindings at their sparse addresses and
restores the same invariant for the next operation.

`Verified.remove` and `Remove.remove` cover keyed removal.
Each page scan compares the query under the declared key order.
An internal hit can move a predecessor or successor into the
separator, or merge and descend. The pair and key operations
transfer the original resident, even when a tied query has a
different representation. Returning just the value releases the
stored key. On a miss, `Pages.Missed` retains the original
store and free-slot chain. A miss can still rebalance the
index, recycle pages and shrink the root.

`Into.Verified.projected` includes the consuming set, key and
value projections. `Into.Projection.history` transfers the
selected field and disposes the other field in the requested
visit order. Set iteration transfers its key and leaves the
scalar unit. `Into.Projection.Pairs.worker` recovers the exact
unread pair iterator. Set creation, size, clearing and empty
reuse delegate to their map operations. -/
