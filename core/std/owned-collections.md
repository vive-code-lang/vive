# Deques, maps and sets of owned values

A collection owns each element you insert. To inspect an element, borrow it through a shared view. To edit a move-only element, open its slot, take the value and close the slot with the edited value. To remove an element, take it out permanently and handle its disposal yourself. Core checks who owns the value on both the success and refusal exits of each call.

| If you need to… | Module | Start with |
| --- | --- | --- |
| Process items in order, with access at either end | [`std.deque`](deque.vive) | [Use a deque](#use-a-deque) |
| Associate an owned value with a key | [`std.map`](map.vive) | [Use a hash map](#use-a-hash-map) |
| Track membership or recover the stored key | [`std.set`](set.vive) | [Use a hash set](#use-a-hash-set) |

The packet example uses `import std.deque as deque` and calls `deque.open` to get a `deque.Entry<T>`. The tables below give the full worker names, such as `deque_open`. In a package, also [select the modules in the manifest](README.md#add-a-module-to-a-program). For `std.map` and `std.set`, see [generic maps and borrowed fields](map.md). For ordered key traversal, see [ordered maps and sets](btree.md).

## Follow one packet through the collections

After [building the Core compiler](../README.md#try-it), run the [packet example](../examples/owned-collections.vive) from the repository root.

```sh
./vive run core/examples/owned-collections.vive
```

The expected result is `{"status":"ok","result":42}`. Follow the owned array in the example to see where 42 comes from.

1. `main` packs the ID 7 and a one-word array containing 35 into a `Packet`. `queue_edit` pushes it into an empty deque.
2. `deque.open` takes the packet out of slot 0. The ticket owns the queue while `queue_edit` adds the ID to the array’s first word. `deque.close` restores the packet and returns the queue.
3. `deque.pop_front` returns the packet. `table.put` stores it under its ID, and `record_id` inserts the ID into a set. Each call takes a separate `word(id)` copy. `table.occupied_open` borrows the retained `id` to find the packet and returns it with a second ticket. After reading 42, `main` restores the packet with `table.occupied_close`.

Follow the `using on fail` scopes in `queue_edit`. A refused push leaves both the queue and packet with the caller. After a successful push, the queue owns the packet, so a refused open only needs to drop the queue. While the slot is open, `on fail drop(packet, slot)` disposes of the detached packet and the ticket if the edit or close refuses.

## Use a deque

Import `std.deque as deque` for the short names, including
`deque.swap`, `deque.rotate_right` and `deque.make_contiguous`.
`deque.runs` lends two `deque.Run<T>` views. Pass the same deque
with each view to `deque.run_len` or `deque.run_get`.
These names refer to the original types and procedures in
[`deque_storage.vive`](deque_storage.vive) and [`owned_deque.vive`](owned_deque.vive).

A `Deque<T>` is mobile when `T` is mobile. It can move between workers
or live in a [host owner](../design/packages.md#own-a-private-record-in-the-caller)
without exposing its ring. End all element loans before moving it.

`deque_init` reserves a ring for `Deque<T>`. Index 0 always denotes the logical front, including when the ring wraps in storage. `deque_len` reads the number of live elements. `deque_capacity` reads the number of slots. `deque_is_empty` returns `bool`. With `import std.deque as deque`, [test the ring directly](tests/collections/intervals.vive) with `if deque.is_empty(&ring)`. [Ring implementation](deque_storage.vive)

| Task | Operations | Contract |
| --- | --- | --- |
| Queue an item | `deque_push_front`, `deque_push_back` | Success transfers the item to the ring. Refused growth returns the deque and the item. |
| Take an item | `deque_pop_front`, `deque_pop_back`, `deque_remove` | Success transfers the resident. An empty end or invalid index refuses with the deque intact. |
| Exchange or remove out of order | `deque_swap`, `deque_swap_remove_front`, `deque_swap_remove_back` | Swap exchanges two residents. Swap removal exchanges the indexed item with the requested end, then pops it. An invalid index leaves the ring intact. |
| Inspect a resident | `deque_front`, `deque_back`, `deque_get` | The result borrows the deque. You can read its length through the same view. End the loan before editing the deque. [Read histories](../bench/deque-gap/check_reads.py) |
| Insert an item | `deque_insert` | Any index through the length is valid. An invalid index or refused growth returns the deque and item intact. |
| Change a resident | `deque_open`, `deque_close` | Open yields the actual element and a ticket. Close returns the deque after restoring the same slot. |
| Walk a range | `deque_iter`, `deque_range` | Use `deque_iter_len(view, walk)` to read the remaining length and `deque_iter_next(view, edit walk)` to advance. Both ends share one interval. [Example](../../examples/stdlib/deque.vive) For edits, import [`deque_iter_mut.vive`](deque_iter_mut.vive) and use `deque_iter_mut` or `deque_range_mut` and restore each item before advancing. [Shared ranges](../bench/deque-range/README.md) · [Mutable visits](../bench/deque-mut/README.md) |
| Rotate | `deque_rotate_left`, `deque_rotate_right` | A count through the length is valid. A larger count refuses before moving any item. A full ring changes just its head. With spare capacity the shorter side moves, in at most three contiguous pieces for a long turn. [Rotation checks](../bench/deque-rotate/README.md) |
| Inspect the physical layout | `deque_runs`, `deque_run_get`, `deque_make_contiguous` | The two shared runs compose the logical sequence. Index each run from zero. Making the deque contiguous puts all residents in the first run and preserves capacity. [Conversion](../bench/deque-contiguous/README.md) |
| Test membership | `deque_contains` | The [structural key example](tests/collections/deque_keys.vive) borrows a resident as the query. Both views survive the search. Use the Boolean result directly in a condition. |
| Search a sorted ring | `deque_lower_bound`, `deque_upper_bound`, `deque_binary_search` | Import the bounds from [`std.owned_deque`](owned_deque.vive) and binary search from [`std.deque_search`](deque_search.vive). Bounds are logical partition indices. Binary search reports the first equal index and a found flag, or the insertion index on a miss. [Search and comparator examples](../bench/deque-search/README.md) |

For a projected key, import `deque_binary_search_by_key` from
[`std.deque_search`](deque_search.vive) and bind `project_deque_key`.
The search drops each key after comparison. For a key that requires
settlement, bind `settle_deque_key` and call
`deque_binary_search_by_key_with_settlement`. Settlement consumes the key
on either exit. Both calls preserve the ring and the needle. Policy updates
survive a refusal. With sorted keys and stable comparisons, an equal key at
the start of the second run wins immediately. Otherwise the result is the
last equal index or the insertion index.

Run the [settlement example](tests/collections/deque_projection.vive) to
observe a hit at the wrap followed by a refusal after consuming a key.

<!-- vive:run -->
```sh
./vive run core/std/tests/collections/deque_projection.vive
```

```json
{"status":"ok","rows":[]}
```

The [execution theorem](../../proofs/lean/ViveProofs/Libraries/Authored/DequeProtocol/Projected/Execution.lean)
follows the selected search and structural comparator. It requires
[finite returns with the specified effects](../../proofs/lean/ViveProofs/Libraries/Authored/DequeProtocol/Projected/Binding.lean)
for the client callbacks. The [search laws](../../proofs/lean/ViveProofs/Libraries/Authored/DequeProtocol/Projected/Model.lean)
then identify the result or the callback that refused at a live index.

[Indexed insertion and removal](../bench/deque-index-shifts/README.md)
preserve order by shifting the shorter side. A long shift moves contiguous
runs inside the same backing, with one adjacent move if the path wraps.

The [range model](../Vive/Core/Reference/Library/WordDeque/Acquire/Model.lean)
accepts exactly `start <= stop <= len`. A successful
[iterator step](../Vive/Core/Reference/Library/WordDeque/Iter/Model.lean)
lends the selected resident and removes it from the remaining window.
Both ends refuse once that window is empty. The deque and Reference memory
stay unchanged. The [run model](../Vive/Core/Reference/Library/WordDeque/Runs/Model.lean)
proves that the two physical windows, read in order, cover the same items.
[Rotation](../Vive/Core/Reference/Library/WordDeque/Rotate/Model.lean)
changes their logical order. Making a ring
[contiguous](../Vive/Core/Reference/Library/WordDeque/Contiguous/Model.lean)
preserves that order and places all residents in one physical run.
Both operations keep the allocation and Reference memory unchanged.

### Check a deque caller

To check how [example callers](../tests/integration/tooling/deques.vive)
use imported deques of words and owned word arrays, run

```sh
./vive coverage core/tests/integration/tooling/deques.vive pick
./vive coverage core/tests/integration/tooling/deques.vive turn
./vive coverage core/tests/integration/tooling/deques.vive first_copy
./vive coverage core/tests/integration/tooling/deques.vive front_or_none
./vive coverage core/tests/integration/tooling/deques.vive has
./vive coverage core/tests/integration/tooling/deques.vive has_word
```

Read `exports[0].proofs.librarySemantics`. Each selected call can
identify a candidate [deque operation](../Vive/Core/Reference/Library/WordDeque/Methods.lean)
or [view, entry or mutable cursor operation](../Vive/Core/Reference/Library/Collection/Ring/Methods.lean).
The reader checks the whole caller, including its arguments, both
outcomes and final Reference memory. A tagged word reply can also
match by receiver and arity without a named SDK call. Its report uses
the SDK operation name, such as `deque.drop` or `deque.resize_copy`.
When `model` names the specification, a fixed bound appears in
`counts.maxReferenceInstructions` and a variable bound in
`referenceInstructionBound`.

`new_queue` returns the empty
deque in `Some`, or `None` on refusal. The [constructor proof](../Vive/Core/Reference/Library/WordDeque/Init/Model.lean)
checks both slot orders and the least sufficient capacity. Requests
above $2^{63}$ refuse before allocation. `pick` borrows the indexed owner
or refuses. `turn` rotates right or refuses a count larger than the
length. `pop` edits a word deque. It returns `0` and the removed item
on success or `1` and `0` for an empty deque. `first_copy` copies
the removed front word into a fresh reply slot. Changing that word
in `wrong_copy` prevents certification. With owned residents,
`front_or_none` returns the first resident in `Some` or `None` for an
empty ring. `last_or_error` takes the final resident from an owning
iterator, returning `Ok(move x)` or `Err(0)`. The [endpoint proof](../Vive/Core/Reference/Library/WordDeque/Pop/Model.lean)
checks both ends in all three forms. For a [drain](../Vive/Core/Reference/Library/WordDeque/Drain/Model.lean),
`drain_end` returns the last unread resident. A successful take shortens
the unread interval by one. `front_or_none` and `drain_end` first
check for length zero. Both checks agree with the worker’s empty
branch. In `early_stop` a guard skips the last
item, so its pop proof is absent. Substituting a constant
count, swapping the append operands or hiding a refusal loses the
corresponding proof. If `librarySemantics` is absent, the reader found
no matching contract.

`has` and `has_word` check [membership](../Vive/Core/Reference/Library/Collection/Ring/Member/Reader.lean).
The scan visits both physical runs in logical order. It returns `true` on
the first match and `false` if neither run contains the query. Owners compare
by their stored words. For a ring of $n$ live items and an owner query
of $m$ words, `has` takes at most $38 + 32n(1 + m)$ Reference
instructions. The bound for `has_word` is $40 + 32n$. The reader checks
the comparator and supports `word` and `owner` residents. The [authored library proof](../../proofs/lean/ViveProofs/Libraries/Authored/DequeKeys/Member.lean)
also covers declared structural keys.

The examples assume a valid ring with capacity at most `2^63` and
initially vacant outputs. For `has`, each owner length must fit in a word.
Read `counts.maxReferenceInstructions` for
a constant bound or `referenceInstructionBound` for a size-dependent
one. These bounds count Reference instructions. They exclude the cost
of native memory transfers and allocation.

### Grow, split or empty a deque

`deque_reserve` and `deque_reserve_exact` take an **additional** count. If it fits, the deque keeps its allocation. Otherwise the first grows geometrically and the second requests the current length plus the additional count. Exact growth allows capacities between powers of two. If the ring wraps, growth relocates a physical run to keep the logical order. Overflow or allocation refusal preserves the original allocation and elements. End and indexed access take O(1) time. Push takes amortized O(1) time with geometric growth. [Exact-reserve histories](../bench/deque-exact/README.md)

`deque_append` moves the donor's elements onto the back of the receiver. The emptied donor keeps its allocation. `deque_split_off` returns the suffix starting at the requested index. A cut at the length returns an empty deque without allocating. A cut beyond the length refuses. Both operations support elements with obligations that the caller must explicitly settle. [Transfer checks](../bench/deque-transfer/README.md)

Import `deque_shrink_to` and `deque_shrink_to_fit` from
[`std.deque_shrink`](deque_shrink.vive). `deque_shrink_to(edit q, minimum)`
targets the larger of the minimum and the live length. It keeps the
backing if that target exceeds half the capacity, even after exact
reservation. Otherwise it moves the elements in order to the smallest
power-of-two capacity that fits, or releases all capacity for a zero
target. `deque_shrink_to_fit(edit q)` sets the minimum to zero.

The [library audit](../../proofs/lean/README.md) checks functional models
against the selected Core procedures. A typed `..0` starts an empty deque
without allocating. [Initialization](../Vive/Core/Reference/Library/WordDeque/Init/Model.lean)
rounds a positive request up to a power of two and refuses above 2⁶³.
For arbitrary Reference values, the [reserve proofs](../Vive/Core/Reference/Library/WordDeque/Reserve/Model.lean)
cover both growth policies. `preserves` proves that growth
retains the ordered sequence and refusal retains the ring and held memory.
`exact_cap` gives the capacity after successful exact reservation.
The [split and append proof](../../proofs/lean/ViveProofs/Libraries/Authored/DequeTransfer/Family.lean)
shows that appending a successfully split suffix back to its prefix
restores the original ring and leaves the new allocation empty.
The rejoin requires no further allocation.
The [shrink proofs](../Vive/Core/Reference/Library/WordDeque/Transfer/Shrink.lean)
follow the selected allocation, append and
[empty release](../Vive/Core/Reference/Library/WordDeque/Transfer/Storage.lean).
The [model](../Vive/Core/Reference/Library/WordDeque/Transfer/ShrinkPlan.lean)
preserves the sequence for arbitrary residents. A refused allocation
preserves the original ring and held memory and counts one attempt.
For disposable elements, the [whole-ring drop](../Vive/Core/Reference/Library/WordDeque/Transfer/Drop.lean)
releases the first run in reverse, then the second in reverse.
`visits_all` proves that this order is a permutation of the logical
sequence. Clear releases elements in forward logical order and retains
the backing. A single Reference drop instruction can dispose of many
residents, so its instruction count does not measure that work.
The [insertion](../Vive/Core/Reference/Library/WordDeque/Insert/Model.lean),
[indexed removal](../Vive/Core/Reference/Library/WordDeque/Remove/Model.lean)
and [pop](../Vive/Core/Reference/Library/WordDeque/Pop/Model.lean) models
track the original resident across transfers. Indexed edits move the shorter
side of the ring. [Swap removal](../Vive/Core/Reference/Library/WordDeque/Swap/Model.lean)
exchanges the requested resident with the selected endpoint, then takes
that endpoint. The caller gets the original resident even if the two
positions coincide. The [resize model](../Vive/Core/Reference/Library/WordDeque/Resize/Model.lean)
accounts for each release during truncation and clear, even when the suffix
wraps. For a copyable item, `deque_resize_copy(edit deq, target, item)`
keeps the prefix and fills any new positions with that item. Native
allocation is outside these proofs.

The [drain model](../Vive/Core/Reference/Library/WordDeque/Drain/Model.lean)
tracks the unread interval as either end yields an original resident.
Closing releases the unread items from the front and
[keeps the survivors in order](../Vive/Core/Reference/Library/WordDeque/Drain/Close/Model.lean)
at the original capacity. Discard then releases the resulting ring.
The Reference model accounts for each release, including nested owners.
With `import std.deque as deque`, call `deque.drain_discard(move drain)`.
The [held owner example](tests/collections/drains.vive) reads a transferred
item after its former deque is gone.

Use [`std.sequence_resize`](sequence_resize.vive) to grow with an owned
seed or generate items one at a time. The [opening proof](../Vive/Core/Reference/Library/WordDeque/Producer/Model.lean)
shows that the retained length plus the quota equals the target and fits
the capacity. The [step proofs](../Vive/Core/Reference/Library/WordDeque/Producer/Pending.lean)
show that each permitted offer then appends the original item, decrements
the quota and preserves capacity and memory. A clone needs at least two
positions left. The last position takes the seed. If the producer stops
early, finish a generator to recover the partial deque or cancel a seeded
resize to recover both the partial deque and seed. [Worked clients](../bench/sequence-resize/README.md)

For a ring you manage yourself, `std.deque_storage` exports three fragments.
`expand RingAdvance pos cap` advances `pos`. `expand RingPrevious pos head cap`
sets it to the position preceding `head`. `expand RingPosition pos base offset cap`
adds the offset and wraps once. Use coordinates below a positive capacity of
at most 2⁶³. Each fragment reads `cap` at the wrap, so pass a literal or a
stable value independent of `pos`.

Choose the close operation according to what you need to recover.

| Operation | Result |
| --- | --- |
| `deque_truncate`, `deque_clear` | Truncate disposes of the suffix in logical order and accepts a length greater than or equal to the current length. Clear resets the head and retains capacity for refill. Both require disposable elements. [Suffix tests](../bench/deque-truncate/README.md) |
| `deque_drain` | Take a half-open range `[first, stop)`. Invalid bounds return the original deque. `deque_drain_finish_empty` returns the surviving deque once all selected elements have been taken. `deque_drain_close` disposes of unread selected elements and returns the survivors. `deque_drain_discard` also disposes of the survivors and frees the backing. [Range-drain replay](../../surface/tests/stdlib/deque-drain/QUALIFIED.md) |
| `deque_into_iter` | Consume the entire deque. Read the unvisited count with `deque_into_len(&iter)`. `deque_into_remaining` recovers the unvisited items as a deque. [`deque_into_discard`](../Vive/Core/Reference/Library/WordDeque/Into/Model.lean) disposes of them from front to back and frees the backing. A plain `drop iter` visits occupied physical slots in reverse index order, which can give a different release order. [Implementation](deque_into_iter.vive) · [Consuming replay](../../surface/tests/stdlib/deque-into/QUALIFIED.md) |
| `deque_filter` | Inspect, keep, replace or remove each resident. Closing early returns the deque with the unvisited suffix intact. [Retention checks](../bench/deque-filter/README.md) |
| `deque_drop`, `deque_release_empty` | Drop disposes of every remaining element. For an element that requires settlement, pop and settle or transfer each owner, then release the empty deque. Premature release returns the nonempty deque. [Resource lifecycle](../bench/deque-gap/README.md) |

## Use a hash map

Import [`owned_map_storage`](owned_map_storage.vive) for lookup, insertion,
removal, capacity management, occupied entries and `map_edit` callbacks.
[`owned_map_core`](owned_map_core.vive)
adds the entry choice, disjoint edits, iterators and drains. [`owned_hash_map`](owned_hash_map.vive)
includes these operations and adds lookups and removals by packed byte string.
To keep the payload in your own rows, use a
[byte index](map.md#assign-ordinals-to-borrowed-byte-strings).

An iterator helper with type parameters `K,V` can use `..ReadMap`
for `map:&HashMap<K,V>`. See [`map_iter`](owned_map_core.vive).
This passes the reference through the call and keeps `map` available
as a lender for the result.

A typed `..0` starts an empty map. Use `map_init` to reserve space for
a number of live bindings. On a `HashMap<K,V>` called `ids`, read the
count with `map_len(&ids)`. With a key in a local variable,
`map_get(&ids, &key)` borrows the value, `map_copy(&ids, &key)`
returns a copy and `map_remove(edit ids, &key)` removes the binding
and returns its value. If you already hold a shared key, pass it directly.

Choose the write operation by deciding what should happen when a key is already present. For a new key, allocation refusal returns the map, offered key and value. [Storage operations](owned_map_storage.vive)

| Operation | Existing key | Missing key |
| --- | --- | --- |
| `map_try_insert` | Refuse, keeping the resident pair and returning both offers. No implicit disposer is required. [Linear value example](tests/collections/insertion.vive) | Transfer both offers to the map. |
| `map_insert_if_absent` | Keep the resident pair, dispose of the offered pair and return `inserted = 0`. | Insert the offered pair and return `inserted = 1`. |
| `map_copy_or_insert` | Return a copy of the resident value. | Store and return the proposed value. |
| `map_intern` | Return the word already assigned to the key. | Use the current entry count as its ID. |
| `map_intern_row` | Return the ID and drop the offered key and initial row. | Intern the key and use the row at its ID, appending the initial row if needed. |
| `map_intern_empty_row` | Return the ID and drop the offered key. | Use the prefilled row or append the row from `EmptyValue<T>`. |
| `map_put` | Keep the original key, replace its value and dispose of the old value and offered key. | Insert the offered pair. |
| `map_merge<P>` | Infer `K,V` from the map. Call the bound `map_merge_values<P,V>` with a shared resident and an editable proposal. Success installs the proposal as in `map_put`. Refusal keeps the resident and returns the key and current proposal. | Insert the proposal directly. [Counting client](../../examples/benchmarks-game/k-nucleotide.vive) |
| `map_entry` | `Occupied` holds a ticket and the original value. The ticket owns the resident key. The equal candidate is disposed of. | `Vacant` holds a ticket with the candidate key and the probe position. |

For `HashMap<PackedBytes,V>`, `map_put_bytes(edit map, key, move value)` packs
the borrowed byte string and calls `map_put`. Refusal returns the value and
disposes of any temporary key. Use `map_copy_bytes` with a shared map view to
copy a duplicable value without allocating a key. Use `map_get_bytes` to
borrow the value.

Import `std.map as table` and use `table.intern` to number distinct keys in the order you see them.
For example, the keys `9, 3, 9` get IDs `0, 1, 0` in an empty map.
Keep that map append-only and use `table.intern` for every insertion.
Deleting keys or inserting arbitrary values can give two keys the same ID.

Run `./vive coverage core/tests/integration/tooling/ordinals.vive number`
to see the Reference guarantee for owner keys. The
[ordering proof](../Vive/Core/Reference/Library/WordMap/Intern/Laws.lean)
relates each stored ID to its position in the sequence of distinct keys.
Only a successful insertion extends that sequence. The
[example](../tests/integration/tooling/ordinals.vive) also includes
`one_based`, whose different return value omits the guarantee.

<!-- vive:check -->
```vive
import std.map as table

pub fn number(edit ids:table.Map<word,word>, keys:view<word>, edit out:mutview<word>)
  for i in 0..keys.len
    out[i] = table.intern(edit ids, keys[i])
```

Use `table.intern_row(edit ids, move key, edit rows, move initial)` when
each ID indexes a row in `buffer<T>`. Start with an empty map, keep it
append-only and use either row operation for every insertion. The vector can
hold prefilled rows beyond the current key count. A new key takes the
next ID and keeps its prefilled row, dropping `initial`, or appends
`initial` at the end. A hit drops both offers and returns the existing ID.
Refusal returns the key and initial row to the caller with the prior IDs,
rows and lengths intact. If the vector grew before the map refused,
it keeps the extra capacity.

Select `number_row` in the same coverage command. The
[row proof](../Vive/Core/Reference/Library/WordMap/Intern/Row/Model.lean)
accounts for both reservations and any discarded offers. Given the
encounter order and at least one row per ID, the result of every
successful write indexes a live row.

Import `std.empty_value (EmptyValue)` and write `instantiate EmptyValue Count` in the module that defines
`Count`. Then `table.intern_empty_row(edit ids, move key, edit rows)` constructs
a row only on an append, after reserving space in both collections.
The initializer uses `..0` and honors any nonzero defaults. For a custom
initializer, bind `EmptyValue<Count>` to a function that takes no
arguments and returns a `Count` on success. Refusal returns the key
and preserves all residents and lengths. Either backing store may
retain extra capacity. [Example with a prefilled row](tests/collections/map_update.vive)

Select `preset` to check the [append with a declared initializer](../Vive/Core/Reference/Library/WordMap/Intern/Row/Fresh.lean).
Its first row starts at seven with an empty history. The reader checks
word defaults, empty buffers, empty slot stores and nested records.
`custom_start` binds a constructor that returns a different value
from the declared default, so it omits the claim.

Other generic functions can import [empty_value](empty_value.vive)
and call `EmptyValue<T>()` without a map. Each binding selects a
concrete type. For example, in the module that defines `Row<T>`,
write `type Counts = Row<word>` and `instantiate EmptyValue Counts`.
The same binding serves other names for `Row<word>`.

With one prefilled row `42`, the offers `(9, 10), (3, 20), (9, 30)`
return IDs `0, 1, 0` and leave rows `[42, 20]`.
[Owned keys, prefilled rows and retry](../tests/integration/allocators/rows.vive)

For an explicit default use `map_copy_or_insert(edit pairs, move key, candidate)`.
The value must be copyable. The caller evaluates the default even on a hit.
These operations consume the key on success and return it if insertion refuses.
They reuse the first vacancy on a miss. Growing the table requires finding
a vacancy in the new storage. Use `map_entry` when you need to create an
owned value only after learning that a key is absent.

### Edit one binding or several

To edit a value and initialize it only if missing, use
[`std.map.EditOrInsert`](map.md#edit-an-item-and-initialize-it-on-a-miss).
It exports the `UpdateMapValue` fragment.

Write `found = map_edit(edit table, &key, edit state, edit args)` to update one value
in place. In the module defining your argument type `A`, bind
`map_edit_value<A,S,V>` to a handler. Its three editable inputs are the
stored value (`V`), caller state (`S`) and arguments (`A`), in that order.
For example, `bind map_edit_value<Change,word,Entry> update_cell` selects
the handler for a `Change` request.

A miss succeeds with `found = 0` and skips the handler. A successful edit
sets `found = 1`. If the handler refuses, no `found` result is returned.
Writes to the value, state and arguments survive either exit.
The physical call is `invoke map_edit table key state args found ?`.

Try the [cell exchange](../tests/integration/objects/storage.vive) from the repository root after `./dev build`. It first looks up key 7 in an empty map, then inserts an entry whose cells are all zero. The handler exchanges cell 63 with the caller’s word. It checks the old value **after** writing.

<!-- vive:run -->
```sh
./vive run core/tests/integration/objects/storage.vive edit_entry
```

```json
{"status":"ok","result":31}
```

The first exchange puts 31 in the cell and 0 in the caller’s word. The handler refuses because the old cell was zero. The second exchange reads the 31 left in the cell, so it succeeds and the caller gets 31 back.

`map_open(move map, query)` extracts an occupied ticket and its value through a shared `query:&K`. Pass `&key` when you own the key. A miss returns the map. On a hit, the ticket owns the map, stored key, cached hash and bucket index. `map_close ticket value map` restores that slot without another hash or allocation. The map becomes accessible again after close. For a disposable ticket, dropping it destroys the remaining table and key. The extracted value stays with the caller. [Packet lookup](../examples/owned-collections.vive)

Use [`std.map.entry`](map.md#insert-or-update-at-the-same-key) if the absence of a key should lead to insertion. Its underlying worker is `map_entry`. Match its `HashMapLookup<K,V>` result immediately or store it for a later decision.

- With `Occupied`, call `map_close` to restore the original or a replacement value. `map_occupied_remove` returns the map and resident key. The caller already holds the value.
- With `Vacant`, call `map_vacant_close` to recover the map and candidate, or `map_vacant_insert` to install a value. Refused growth returns the ticket and value for retry.
- `map_occupied_key` and `map_vacant_key` lend the ticket's key through a shared view. Pass the view directly, or pass `&ticket`. End that loan before closing the ticket. For values requiring settlement, remove and settle each resident, then call `map_release_empty`. [Entry and resource checks](../bench/map-entry/README.md)

`map_get_disjoint_mut` accepts a slice of queries and returns a ticket plus value slots in query order. Missing keys leave vacant slots. Two queries resolving to the same resident cause refusal before any resident moves. Return values in the occupied positions to `map_disjoint_close` to recover the map. [Disjoint lookup](../bench/hash-disjoint/README.md)

### Traverse or drain a map

| Task | Calls and ownership |
| --- | --- |
| Read pairs | Start `map_scan_next` at word position zero and pass the same shared map on each step. Multiple positions and returned loans can coexist. Start a fresh scan after mutation. For a typed position with a remaining count use `map_iter`. [Borrowed iteration](borrowed-iteration.md) |
| Edit values | `map_iter_mut` lends the key and transfers one value at a time. Return the edited value with `map_iter_mut_put` before advancing. `map_values_mut` exposes just values. [Mutable scan](../bench/map-mut/README.md) |
| Keep or extract pairs | `map_filter_next` yields the value and a visit. Keep restores a value. Take transfers the key as well. Closing early preserves unvisited entries. [Filtering](../bench/map-filter/README.md) |
| Consume pairs | `map_into_iter` takes the table. `map_into_next` transfers a key and value, and `map_into_len` counts unread pairs. `map_into_release_empty` closes an exhausted iterator or returns a nonempty iterator on refusal. [Consuming iteration](../bench/map-iteration/README.md) |
| Consume one field | `map_into_keys` and `map_into_values` transfer the selected field at each step and dispose of its partner. `map_into_projection_len` counts unread pairs. `map_into_projection_pairs` recovers both fields of the remaining entries. |
| Empty a table for reuse | `map_drain_next` transfers each pair from a `map_drain`. After the last transfer, `map_drain_finish_empty` returns the empty map at its original capacity. For disposable entries, `map_drain_close` disposes of any unread pairs and returns the map. `map_into_discard` and `map_drain_discard` also free the backing. [Drain checks](../bench/hash-drain/README.md) |

## Use a hash set

The [relation queries](map.md#store-keys-without-values) borrow both sets.
Use `set_is_subset(&a, &b)` to ask whether every key in `a` belongs to
`b`. `set_is_superset` reverses that test. `set_is_disjoint` asks
whether the sets have no common key.

`set_init` reserves space for `HashSet<K>`. `set_contains` tests membership while preserving the query. `set_try_insert` transfers a new key or refuses and returns the offer. `set_insert_if_absent` transfers a new key on success. On a duplicate it keeps the resident, disposes of the offered key and returns `inserted = 0`. Refused growth returns the set and the offered key. [Set implementation](owned_hash_set.vive)

Use `set_replace` to keep the **offered** key when two equal keys own distinct allocations. Success yields `None` for a new key or `Some(old)` containing the displaced resident. Refusal returns your original key. The [ordered set](btree.md#replacing-an-equal-key) uses the same `Option<K>` result. [Replacement histories](../bench/hash-set-replace/README.md)

`set_take` transfers the original stored key, and `set_erase` disposes of it. For a predicate walk, open `set_filter`, borrow each key with `set_filter_item` and choose `set_filter_keep` or `set_filter_take`. `set_filter_close` returns the set with unvisited residents intact. `set_clear` disposes of residents and keeps capacity. `set_drop` also frees storage. [Filtering](../bench/hash-filter/README.md) · [Set algebra](../bench/set-algebra/README.md) · [Capacity and clear](../bench/hash-storage/README.md)

## Look up and remove by a borrowed key

A shared lookup lends the resident from the **collection**. You can release an independently owned query as soon as lookup returns. End the result loan before editing the collection. For `PackedBytes` keys, pass a byte view or a checked window such as `query[start,count]`. Lookup hashes the window directly and allocates nothing. [Typed lookup examples](../bench/borrowed-hash/collections.vive) · [Packed-byte queries](../bench/packed-lookup/README.md)

| Task | Shared `&K` query | Byte query for `PackedBytes` |
| --- | --- | --- |
| Borrow map key and value | `map_get_key_value` | `map_get_key_value_bytes` |
| Borrow map value | `map_get` | `map_get_bytes` |
| Borrow set key | `set_get` | `set_get_bytes` |
| Remove and transfer map key and value | `map_remove_entry` | `map_remove_entry_bytes` |
| Dispose of map key and transfer value | `map_remove` | `map_remove_bytes` |
| Remove and transfer set key | `set_take` | `set_take_bytes` |
| Remove and dispose of set key | `set_erase` | `set_erase_bytes` |

Removal preserves the query and searches once. A miss leaves its outputs vacant. The operations that dispose of the key require an implicit key disposer. To test membership, call `map_contains(&map, &key)` or `set_contains(&set, &key)`. Either can run while you hold a loan of a resident. To transfer the resident after its last use, call `set_take(edit set, &key)`. If you already have a shared query, pass it directly.

## Choose how keys compare

The default tables use structural keys. A `K:key` can be a word, a fixed-width or interval integer, an owned word array or a record of key fields. An integer contributes one 64-bit word to the structural hash. Negative values are sign-extended. Equality examines integer values, array lengths and contents, and record fields in declaration order. Independently allocated keys can compare equal. A structural key excludes buffers and indexed storage, including inside a record. The map value type has no key bound. Full-hash collisions require a content comparison. The default deterministic hash is intended for trusted inputs. [Structural key library](structural_keys.vive)

The workers in [`std.structural_keys`](structural_keys.vive) read their key operands.
A `u8` or shared `&u8` compares and folds by its unsigned value from 0 to 255.
The [collection reader](../Vive/Core/Reference/Library/Collection/Octet.lean)
proves that reading the octet’s bits gives the same word as `u8.to_word`.

With two `owner` values, `equal_owner(left, right)` refuses if they differ.
With two `&owner` loans, `equal_ref_owner(a, b, edit same)` writes
1 for equal contents or 0 for different contents. Use
`compare_ref_owner(a, b, edit order)` for lexicographic order
(0 for less, 1 for equal, 2 for greater). The folding operations,
such as `fold_u8(byte, edit state)`, update a running hash. Structural
keys and packed byte queries share the [FNV-1a word fold and SplitMix64 finalizer](hash_words.vive).
`std.structural_keys` exports the `Fnv64` constants and `FoldWord` fragment.
`std.splitmix64` exports the `SplitMix64` fragment.

For a custom policy, import [`hash_policy.vive`](hash_policy.vive). A `PolicyMap<K,V,P>` or `PolicySet<K,P>` owns its builder `P`. In the builder's module, bind `policy_hash<P,K>` to a procedure taking shared `policy:&P` and `key:&K` inputs and returning a word digest. The [word-key example](../bench/hash-bound/policies.vive) installs its rotating hash with this binding.

```vive
bind policy_hash<RotateBuilder,word> rotating
```

Bind `policy_equal<P,K>` as well when the equivalence relation changes. It takes `policy:&P, left right:&K` and succeeds for equal keys. Equal keys must produce the same digest under the installed builder. Rehash uses cached digests.

Lookup, capacity and hasher access borrow the collection. In `k v := policy_map_get_key_value(table, &query)`, both results borrow `table`. End these loans before removing the pair with `removed old := policy_map_take_entry(edit table, &query)`. Removal also borrows the query. A set uses `policy_set_get` and `policy_set_take` with the same input modes.

On refusal, `policy_map_try_insert` returns its offered pair and a `duplicate` flag. The flag is 1 for an existing key and 0 for a hash or insertion refusal. A duplicate `policy_set_insert_if_absent` disposes of its candidate and succeeds with `inserted = 0`. A refused insertion returns the candidate. [Custom equality and hash](../tests/integration/place_values/policy.vive) · [Policy callers](../bench/hash-bound/words.vive)

## Storage, costs and evidence

The map stores the digest, key and value in one bucket allocation. It probes linearly, grows before crossing 75% occupancy and closes deletion holes by shifting entries backward. A word key's placement digest is the low 64 bits of its product with 11400714819323198485. The high half of the product of the digest and bucket count selects the home bucket. This spreads consecutive and aligned IDs across the table. Other keys use their structural hash. Growth reserves replacement storage before transferring any residents. [Map source](owned_map_core.vive) · [Reserve and shrink](../bench/hash-resize/README.md)

The set borrows each key for lookup, insertion and rehash. A word key goes directly through [SplitMix64](hash_words.vive). Other keys use their structural hash. The low bits select a chain of indexed slots. For N slots, the directory has 2N bucket heads followed by N next links. Links store slot index plus one, with zero ending a chain. Removal puts the slot on a free list and preserves the other resident positions. Zero reservation needs no backing. Positive reservations round up to a power of two with a minimum of four slots. Insertion into a full nonempty set requests four times its capacity. Dense growth reserves cells and builds a new directory. Compaction builds both replacement stores. Allocation refusal precedes any resident transfer. Rehash visits the keys and can temporarily require both generations of storage. [Set source](owned_hash_set.vive) · [Directory allocation](hash_table_storage.vive)

For fixed-size keys and well-distributed hashes, lookup and removal take expected O(1) probes, and insertion takes amortized O(1). Collisions can require O(n) probes. Hashing and equality also pay for the key data they inspect. Hash iteration order is unspecified.

The compiler derives record traversal for `value.hash` and `value.eq` as ordinary checked procedures before interpretation or emission. `ref.hash` folds the same words from an immutable key and supports nested field loans. The structural digest is independent of word-key bucket placement. `slots<T>` holds one element or a vacancy at each index. `slots.move` checks both endpoints before transferring an element. The [Lean storage model](../Vive/OwnedSlots.lean) proves ownership conservation for its modeled moves and disposal. The full collections, derivation pass and native adapters have behavioral checks. [Collection conformance](../bench/owned-collections/check.py) · [Derived-key checks](../bench/derived-keys/check.py) · [Recorded C++ and Rust lifecycle measurements](../bench/owned-collections/README.md)

Ordinary refusal follows the procedure's declared ownership contract. An explicit `fault` stops execution and destroys live owners in the active frames. The reference CLI reports the fault location. The scalar native export returns false and leaves its output unwritten.
