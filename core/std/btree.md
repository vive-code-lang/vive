# Ordered maps and sets

Use a B-tree to find the nearest key, read an interval, or remove entries in sorted order. A standalone Core file imports [`btree.vive`](btree.vive) for `BTreeMap<K,V>` or [`btree_set.vive`](btree_set.vive) for `BTreeSet<K>` by relative path. Both compare keys under `K:ord`. The map imposes no ordering requirement on `V`.

A word, word owner, or structurally ordered record can be a key. Mark fields with `order` to compare just those fields in a record or resource. Two keys with the same declared priority then name one binding, even if each carries a different allocation. Choose an insertion operation based on which object the caller needs to recover. [Projected keys and custody checks](../bench/btree-order/README.md)

| Task | Start with |
| --- | --- |
| Create a tree or inspect its size | `btree_init` reserves space for the requested entry count and returns no tree on refusal. Read the size with `btree_len`. The set equivalents are `btree_set_init` and `btree_set_len`. |
| Keep the existing binding | `btree_try_insert` moves both inputs on success. A duplicate or allocation refusal returns the map, candidate key and value. `btree_set_try_insert` returns the set and candidate. |
| Consume duplicates | `btree_insert_if_absent` returns 1 for a new pair. On an equal key it drops both offers, retains the original pair and returns 0. `btree_set_insert_if_absent` applies the same rule to its key. |
| Replace a value | `btree_put` keeps the resident key, installs the offered value and drops the old value and offered key. Both this and `btree_insert_if_absent` require implicit disposers and return both offers on allocation refusal. [Insertion example](tests/collections/insertion.vive) |
| Read an entry without removing it | Use a [borrowed lookup](#borrowed-lookups), or start a [shared scan](#shared-iteration). Try the [runnable bounded scan](borrowed-iteration.md#walk-a-bounded-set). |
| Edit the value or insert on a miss | [Open an entry](#occupied-and-vacant-entries). To replace the key itself, [recover the displaced key](#replacing-an-equal-key). |
| Transfer one resident to the caller | `btree_remove_entry` borrows a query and returns the original pair. `btree_remove` returns its value and requires an implicit disposer for its key. Both preserve the query and leave the output vacant on a miss. `btree_set_take(edit set, &query)` returns the stored key. |
| Transfer the smallest or largest resident | `btree_pop_first` and `btree_pop_last` return a pair. `btree_set_pop_first` and `btree_set_pop_last` return a key. An empty tree takes the refusal exit with the tree intact. |
| Change several entries | Use a [directional cursor](#ordered-cursors) to start at one key, [mutable iteration](#mutable-iteration) to alternate ends, or [retain](#filter-split-or-merge-trees) to remove selected entries. |
| Release storage or prepare for refill | [Clear](#clearing-a-tree) when contents have implicit disposers. [Consume](#consuming-iteration) to settle each object yourself. |

## Borrowed lookups

`btree_get_key_value` lends a resident pair, `btree_get` lends its value and `btree_set_get` lends a key. Each takes a shared tree view and a separate shared query of the key type. The returned reference is tied to the tree view. Release the query immediately, keep the tree view until the result’s last use, and end both loans before editing the tree. Lookup allocates no storage and leaves the binding in its slot. A miss leaves the output vacant. [Owned queries and resource values](../bench/ordered/custody.vive)

For a Boolean membership test, call `btree_contains(&tree, &query)` or `btree_set_contains(&set, &query)`. Both work while you hold a view of a resident. Use `btree_copy(&tree, &query)` for a copyable value that must outlive a tree edit. To get the closest resident to a bound, use `btree_bound` or `btree_set_bound`. The `exclusive` flag skips an equal key and `reverse` searches toward smaller keys. The [bounded lookup client](../bench/btree-bounds/bounds.vive) keeps the first pair live while seeking its neighbor by the resident key. Its [fixtures](../bench/btree-bounds/fixtures.vive) include gaps and the maximum word key.

## Shared iteration

`btree_iter` lends pairs and `btree_set_iter` lends keys. Both store a range and an exact remaining count. Alternate `*_iter_next` and `*_iter_next_back` to read from opposite ends of the same interval. `btree_iter_len(parent, it)` and `btree_set_iter_len(parent, it)` count the unvisited residents. Both read the cursor without an edit grant. For a key or value projection use `btree_projection_len(parent, it)`. The [example](tests/collections/tree_lengths.vive) counts entries after stepping from either end. For only the keys or values of a map, use `btree_keys` or `btree_values` and their `_next` and `_next_back` operations. Each result can outlive its iterator while the original shared view remains live. [Iterator and projection implementation](btree.vive)

`*_iter_try_clone` copies both traversal paths and the remaining length. The two positions advance independently over the same view. Bounded ranges support `*_range_try_clone`. Cloning a nonempty position can refuse allocation and preserves the original position. Cloning an exhausted position needs no path allocation. [Bounded set example](../spec/examples/ordered-iterator-clone.vive) · [Rust comparison](../bench/btree-iteration/README.md)

For a one-directional shared map scan, `btree_read_start` opens at an end and `btree_read_from` opens at a bound. `btree_read_next` advances along one path. `btree_read_try_clone` copies that path and its direction at the current position, including after a seek. An active clone allocates one stack proportional to tree height. Refusal preserves the original, and exhaustion needs no allocation. [Directional clone checks](../bench/btree-bounds/clone_check.py)

## Shared set ranges

Use `btree_set_range_all` for the whole tree, `btree_set_range_from` for a lower bound, `btree_set_range_to` for an upper bound, and `btree_set_range` for both. Each bound has a strictness flag. Zero includes the endpoint and a nonzero flag excludes it. For maps, the corresponding names begin with `btree_range`.

Opening a range reserves two traversal stacks and can refuse allocation. The caller keeps the tree on either exit. `btree_set_range_next` and `btree_set_range_next_back` reuse these stacks to borrow keys from opposite ends. Once the ends meet, both stay exhausted. The set wraps the map range and its private declaration ties both stacks to the tree field in the same set. [Set range implementation](btree_set.vive) · [Mixed traversal and allocation failures](../bench/btree-bounds/range_check.py)

## Shared extrema and set relations

`btree_first_key_value` and `btree_last_key_value` lend the first and last map entries. `btree_set_first` and `btree_set_last` lend the corresponding set keys. Each descends one side of the tree without allocating and takes the refusal exit on an empty tree. Use `btree_len` or `btree_set_len` to read size through the shared view, and `btree_is_empty` or `btree_set_is_empty` for a Boolean emptiness test.

`btree_set_is_subset`, `btree_set_is_superset` and `btree_set_is_disjoint`
borrow both sets and return `bool`. With shared views `a` and `b`, write
`if btree_set_is_subset(a, b)` to test the relation. Pass
`word(btree_set_is_subset(a, b))` to select a generic call's `word` specialization.
A [resident key](tests/collections/tree_lengths.vive) can stay on loan
throughout the call. Allocation refusal leaves both views intact for retry.

Sizes and extrema can decide the answer without allocating, including
when two ranges share just an endpoint. Otherwise, for comparable
sizes, two readers merge the ordered streams in linear time. Subset
stops at the first missing key and disjointness stops at the first
match. When the smaller set has at most one sixteenth as many keys
as the larger, one reader visits the smaller set and probes the larger
tree for membership. See the [Rust comparison, refusals and timings](../bench/btree-relations/README.md).

## Lazy set algebra

Open `btree_set_union`, `btree_set_intersection`, `btree_set_difference` or `btree_set_symmetric_difference` with two shared views. Pass the same views in the same order to `btree_set_algebra_next`. Each step lends a key in ascending order. Opening can refuse allocation with both owners intact. Further steps allocate nothing and stay exhausted after the last key. Closing the position releases its paths. Keep both views while using a returned key.

When equal keys have different payloads, union lends the left resident.
Intersection lends the left resident during a merge or at a shared
endpoint. During a probe, the reader advances once per candidate,
tests membership in the other tree and lends that same candidate on
a match. It can therefore lend a right resident when the right set
is smaller. Difference always lends left residents, including when
it probes for missing keys. See the
[tagged residents and allocation checks](../bench/btree-set-algebra/README.md).

`btree_set_algebra_size_hint` takes the same views and position as the advance operation. It returns lower and upper bounds on the remaining count without advancing. Both bounds are zero after exhaustion. A clone starts with the same bounds and tracks its own advances. [Suffix and size-hint checks](../bench/btree-set-algebra/check_hints.py)

## Occupied and vacant entries

`btree_entry` takes the map and a candidate key. It searches without allocating and gives the caller a ticket that holds the map until the caller finishes the operation.

| Lookup | Caller receives | Recover the map |
| --- | --- | --- |
| Hit | `BTreeOccupied<K,V>` holds the original key. The caller receives the resident value. The equal candidate is disposed of implicitly. | Pass the edited or replacement value to `btree_occupied_close`. A caller replacing a resource value keeps its settlement duty. |
| Miss | `BTreeVacant<K,V>` holds the candidate. | `btree_vacant_close` returns the map and candidate. `btree_vacant_insert` takes a value and returns the map on success. On allocation refusal it returns the ticket and value for retry or cancellation. |

Use `btree_entry_recover_key` when the candidate needs explicit settlement.
On a hit you get the candidate back alongside the occupied ticket and
resident value. The ticket holds the original key, even if an equal
candidate has a different payload. On a miss the vacant ticket owns the
candidate. Borrow a ticket’s read-only key with `btree_occupied_key` or
`btree_vacant_key`. Release the loan before closing the ticket or inserting.
The [entry proof](../../proofs/lean/ViveProofs/Libraries/BTree/Entry/Ticket/Recover.lean)
tracks both keys through the reference machine. The [resource-key
checks](../bench/btree-order/README.md) also test release order.

A vacant ticket saves the leaf and insertion position. If both the leaf and the arena have space, insertion reuses the position. A full leaf or arena requires splitting or growth. After refusal, a retry searches again because an arena may have grown. [Entry custody clients](../bench/ordered/custody.vive)

## Replacing an equal key

`btree_set_replace` returns `None` on insertion or `Some(old)` on replacement. The [option](option.vive) owns the displaced key, including its settlement duty, and can outlive further edits to the set. On refusal the caller keeps the incoming key. [Resource-key client](../bench/btree-order/keys.vive)

`btree_replace_or_vacant` replaces the key in its existing map slot on a hit, preserving the value and returning the former key without allocating. On a miss the vacant ticket holds the map and candidate. Insert a value or recover both with `btree_vacant_close`. [Replacement checks and timings](../bench/btree-order/README.md#replacing-a-resident-set-key)

## Ordered cursors

A cursor takes the map and fixes a traversal direction. Start at the least key with `btree_cursor_start` or the greatest with `btree_cursor_last`. `btree_cursor_seek` starts at the first key at or above a query and `btree_cursor_seek_back` at the last key at or below it. Set the exclusive flag to skip an equal key. A bound outside the available keys in that direction opens an exhausted cursor. Allocation refusal leaves the map with the caller.

1. `btree_cursor_next` transfers the current value to the caller and returns a visit holding the position and resident key. An unsuccessful step returns the cursor.
2. Inspect the key with `btree_visit_cmp`, `btree_visit_key_word` or a loan from `btree_visit_key`. To inspect a nested field or span, borrow the visit with `ref.local view visit` and project the key with `ref.field resident view key`.
3. Release the key loans and pass a value of the original type to `btree_visit_close`. This recovers the cursor with the updated binding in key order.
4. `btree_cursor_close` returns the map at any position. [Seek, edit and early close](../bench/ordered/traversal.vive)

For a set, open `btree_set_cursor` at an end or `btree_set_cursor_bound` at a bound. A nonzero reverse flag moves toward smaller keys. `btree_set_cursor_next` gives a visit with a read-only `entry.key` projection. End the loan and call `btree_set_visit_close` to advance. `btree_set_cursor_close` returns the set.

## Mutable iteration

`btree_iter_mut` and `btree_values_mut` take the map and return an exact-size iterator. For an interval, use `btree_range_mut`, `btree_range_mut_from` or `btree_range_mut_to` with borrowed keys and a strictness flag per bound. Zero includes the endpoint. Opening reserves two stacks and returns the original map on refusal.

Alternate `btree_iter_mut_next` and `btree_iter_mut_next_back` over one unvisited interval. Each step yields the value and a ticket holding its key and iterator. An entry ticket lends its key through `btree_iter_mut_key`. A value-only ticket keeps its key private. `btree_iter_mut_put` restores the original or replacement value and returns the iterator. This protocol supports one outstanding value at a time. `btree_iter_mut_close` recovers the map at any position. Advancing, putting and closing allocate no storage. [Mixed-end traversal, early close and refusals](../bench/btree-mut/README.md)

## Filter, split or merge trees

- To filter a map in key order, open `btree_retain` and call `btree_retain_next` for a visit and its value. Inspect the key with `btree_retain_key`. Pass a value to `btree_retain_keep` to put the key and that value back in the original slot. To free the slot and receive the key, call `btree_retain_remove`. The value stays with the caller. `btree_retain_finish` restores the tree, including its unvisited entries. The corresponding set operations begin with `btree_set_retain`. [Filter clients and checks](../bench/btree-retain/README.md)
- `btree_split_off` and `btree_set_split_off` borrow a query of type `ref<K>`. Keys below the query stay in the original tree, and keys at or above it move into the returned tree. Reservation precedes transfer. An interior split transfers the smaller partition between arenas. [Split cases and costs](../bench/btree-order/README.md#splitting-at-a-borrowed-key)
- `btree_append` and `btree_set_append` merge the donor into the destination and empty the donor. On equality the donor resident survives and the destination resident needs an implicit disposer. Two nonempty inputs require a new arena. Allocation refusal preserves both trees. An empty destination can take the donor’s entire arena. [Append clients and refusals](../bench/btree-order/README.md#appending-ordered-collections)

## Consuming iteration

`btree_into_iter` and `btree_set_into_iter` take the tree and reuse its storage. `*_into_next` and `*_into_next_back` transfer each original pair or key exactly once. Each end descends one tree spine on its first step and then advances through the existing nodes. Alternate ends freely and read the exact remainder with `*_into_len`. Both stay exhausted after meeting. Conversion, advancement and disposal allocate nothing.

To transfer only the keys or values, call `btree_into_keys` or `btree_into_values`. Their `_next` and `_next_back` operations transfer the selected object and dispose of its partner. Recover the unread pairs with `btree_into_projection_pairs` to settle them yourself.

These iterators are resources that the caller must close. `*_into_drop` disposes of the unread entries in ascending order. For keys or values with settlement duties, transfer every resident and call `*_into_release_empty`. Premature release returns the iterator for retry. [Ownership and Rust comparison](../bench/btree-into/README.md)

## Clearing a tree

`btree_clear` and `btree_set_clear` dispose of entries in ascending order and release the backing storage. For each map pair the key is disposed of before its value. The empty tree supports lookup, cursors, ranges and insertion. A refused first insertion returns the empty tree and its inputs. Use `btree_clear_reuse` or `btree_set_clear_reuse` to keep the backing for refill. Both clear policies require implicit disposers.

For entries with explicit settlement duties, consume the iterator and settle or transfer each entry. `btree_into_reuse_empty` or `btree_set_into_reuse_empty` recovers an empty collection with the original backing. A premature request returns the same iterator at the same position. To finish with the tree, `btree_drop` and `btree_set_drop` release disposable contents. The reference machine visits slots in reverse storage order. Use `*_clear` for ascending key order. `btree_release_empty` releases an empty map after a drain and returns a nonempty map intact. [Clear and refill checks](../bench/btree-into/README.md#clearing-and-refilling)

## Storage and costs

An inclusive seek stops when it finds an equal key. Otherwise it saves
the nearest candidate in the requested direction and follows the child
that could hold a closer key. A single `btree_bound` lookup saves one
candidate and allocates no path. A cursor keeps ancestor positions so
it can continue past the first result.

A traversal uses two words per active level. At a leaf they track the next
and last positions in its run of entry indices. A scan can then advance
without rereading the node count or checking for children at each step.
The [traversal proof](../../proofs/lean/ViveProofs/Libraries/BTree/Traversal/Advance/Worker.lean)
relates each step to its rank in the ordered tree.

Append and split place the entries of a new arena in key order. The
tree can build its index by counting down through the slots. A split
that pops entries from one end prepares the new index before it moves
the first pair. When rebuilding an existing arena, the tree follows
saved links so the surviving entries can stay in their original slots.

The rebuild visits children from right to left. Each pending child
holds its subtree size, level and the address of the next separator.
After filling a leaf, the rebuild puts the next entry in that separator
and follows its left edge. This uses the reserved nodes as a stack.

A node holds up to nine entry indices and ten child indices. Each
non-root node has at least four entries, and all leaves have the same
depth. Insertion splits full nodes before descent. Removal borrows
from a sibling or merges children before descent. Even when the key
is absent, rebalancing can empty the root. Its only child then
becomes the new root.

Balancing moves indices. Deletion borrows the entries while editing
the nodes, then takes the selected pair. Removing a key or popping
an endpoint returns its slot to the same free list. Empty nodes
have their own free list. The entry arena is full when the live
count reaches its capacity. In that case insertion looks for an
equal key before growing. Growth can relocate slots while preserving
their contents.

A lookup or single-entry edit visits O(log n) nodes. Growing an arena costs O(n) on that insertion, with geometric growth over successive insertions. Seeking and scanning k entries costs O(log n + k) node visits and O(log n) scratch words. Structural comparison also depends on key size.

Core checks moves, loans, both procedure exits and disposal obligations.
The [ordered proof reader](../../proofs/lean/checks/Ordered.lean) matches
checked workers to Lean proofs for the reference machine. For a valid
ordered arena and key, the [bound proof](../../proofs/lean/ViveProofs/Libraries/BTree/Bound/Worker.lean)
shows that the lookup borrows the closest eligible pair or reports
absence. Both exits leave memory unchanged. The [shared seek proof](../../proofs/lean/ViveProofs/Libraries/BTree/Traversal/Seek/Worker.lean)
also covers refusal to allocate the traversal path.

[Proofs for repeated visits](../../proofs/lean/obligations/operations.md#ordered-collections)
cover owning cursors and mutable iterators, including calls after exhaustion.
A map visit lends the original value. Closing it installs the replacement
in the same slot with the same key. A set visit restores the whole map
when the hidden value is zero, as supplied by set insertion.

The Lean growth theorems cover indexed storage operations.
[Ordered collection tests](../bench/ordered/README.md) exercise tree
balancing and generated native code by inspecting node occupancy,
subtree bounds, leaf depths, arena reuse, original owner identity and
release order.
