# Linked list

Use `LinkedList<T>` when you need to insert or remove elements around a moving position. A cursor follows links in either direction and can edit a node without searching from the head again. For indexed access, see the [owned vector](owned-vector.md). Import [linked_list.vive](linked_list.vive) for the list, its cursors and shared or mutable iteration. Import [list_into_iter.vive](list_into_iter.vive) to consume it.

## Keep several orders over the same rows

If you already own the rows, use [slot links](slot_links.vive) to
order them without moving the payloads or allocating nodes. Declare a
`SlotLink` field for each order and a separate `SlotOrder` for its two
endpoints. Slot `k` names `rows[k - 1]`. Zero means no neighbor.

For one order with at most 255 addressable slots, use `SlotLinkOf<u8>`
and `SlotOrderOf<u8>`. A link then takes two bytes. Pick the same
unsigned ID type for the link and both endpoints. You can still pass a
word to `AppendSlot`. If it does not fit the link's ID type, the append
refuses before either neighbor changes.

<!-- vive:check -->
```vive
import std.slot_links (AppendSlot, SlotLink, SlotLinkOf, SlotOrder, SlotOrderOf, UnlinkSlot)

pub record Cell repr C queued:SlotLink held:SlotLinkOf<u8> derive copy forget

pub fn example()
  rows:Cell[3] := ..0
  queue := SlotOrder(..0)
  holds:SlotOrderOf<u8> := ..0
  expand AppendSlot rows queued queue 2
  expand AppendSlot rows held holds 2
  expand UnlinkSlot(rows, queued, queue, queue.first)
  guard queue.first == 0, holds.first == 2
```

Each nonzero ID must name a row at a stable index. Append a detached slot and unlink
only a member of the chosen order. Both operations refuse slot zero,
even in wrapping arithmetic. Unlinking repairs its neighbors
and leaves its own fields available to the caller. They do not prove
membership. The [complete example](tests/collections/orders.vive)
also removes an interior slot, empties the queue and reuses a slot.

Use the lower-level `JoinSlots rows member chain left right` to link
two neighbors. A zero on either side updates the corresponding endpoint.
It reads both IDs before writing either link. The caller maintains
membership and keeps the order separate from the row storage.

## Reuse stable row IDs

Import [slot pools](slot_pool.vive) and instantiate `SlotPool Entry Id Prefix`
for a buffer of rows with a `next:Id` field.
Use an unsigned ID and a distinct prefix for each pool in a module. Row zero
anchors the free chain. ID `k` names `rows[k]` and remains stable when the
buffer grows. A zero link ends the chain.

To reserve for a batch before changing other state, compute
`need = rows.slot_extent(count)` and use `buffer.reserve rows need ?`.
This shared query works with every prefix. It returns an absolute capacity
that includes row zero even when the pool is empty. It does not allocate,
initialize rows or inspect the free chain. Recycled rows can reduce the
space used. The sum refuses on word overflow. Preparation still checks
that each new ID fits its declared type.

With prefix `slot`, `rows.slot_prepare(0)` returns the free head. Pass its
result as `prior` to prepare the next row in the same chain. Always walk from
zero, and keep the chain intact until you commit. Preparation may append
empty rows. An ID that exceeds the chosen width refuses before the append.
If staging the payload fails, the prepared rows stay available for retry.

`rows.slot_claim(id)` consumes the **current prepared head**. Claim a batch
in preparation order. Keep the `next` field intact until that row is claimed.
`rows.slot_take()` prepares and claims one row immediately. After detaching
a live row from its other memberships, `rows.slot_recycle(id)` returns it
to the head. Recycling writes the free link and preserves the rest of the
payload for its next user. A recycled ID can refer to a different
item later. Retire outstanding uses of the ID before recycling it.

The default initializer is `Entry(..0)`. For a row with a private owner,
write `instantiate SlotPool Row u8 slot (new_row())`. Return a fresh
row with a zero link. The pool evaluates the expression once for the
anchor and once per appended row. Reusing an ID skips it. If construction
fails, rows already appended stay available, including the anchor.
The [owned pool example](tests/collections/orders.vive) reuses the
same payload even when the constructor would refuse a new row.

If a free row should contain no payload, keep the links in the pool
and the item at the same ID in a `slots<T>` store. Prepare the ID, move the item into
the store with [`state_store`](../design/packages.md#keep-private-state-between-c-or-c-calls),
then claim the ID. This order leaves the ID on the free chain if the
store cannot grow. Remove the payload before recycling its ID.

To use a pool ID with slot links, lend the initialized rows past the anchor.
In the borrowed suffix, the link at index `k - 1` belongs to pool row `k`.

<!-- vive:check -->
```vive
import std.slot_pool (SlotPool)
import std.slot_links (AppendSlot, SlotLinkOf, SlotOrderOf)
import std.owned_vector (vector_push)

methods slot_take
pub record Row repr C next:u8 queued:SlotLinkOf<u8> derive copy forget
instantiate SlotPool Row u8 slot

fn enqueue(edit rows:mutview<Row>, edit queue:SlotOrderOf<u8>, id:u8)
  expand AppendSlot rows queued queue id

pub fn main()
  using rows:buffer<Row> := ..0
  queue := SlotOrderOf<u8>(..0)
  id := rows.slot_take()
  enqueue(edit rows[1..], edit queue, id)
  guard queue.first == id
```

The [order test](tests/collections/orders.vive) detaches the rows through
the same suffix before recycling their IDs.

## Run two traversals

After [building Core](../README.md#try-it), run these commands from the repository root. The first argument to `list_iterate_run` is the number of two-word payloads. The second chooses the traversal.

```sh
./vive run core/bench/linked-list/list_iterate.vive list_iterate_run 2 1
./vive run core/bench/linked-list/list_iterate.vive list_iterate_run 2 4
```

Both print `{"status":"ok","result":9147048702}`. Mode `1` borrows each payload from the front, reads it and drops the reference. The list still owns both payloads when the walk ends. Mode `4` moves the list into an iterator, takes a payload from the front and then one from the back, and drops each after reading it. With two elements the two walks observe the same payloads in the same order and fold the same remaining counts into their result. In the [client](../bench/linked-list/list_iterate.vive), compare `read_pass` with `consume`.

## Build, read and empty a list

| Task | Operations and ownership |
| --- | --- |
| Allocate storage | `list_init` creates an empty list with the requested capacity. A refusal leaves the output vacant. `list_reserve` requests space for a **total** number of elements. |
| Add or take an endpoint | `list_push_front` and `list_push_back` take the incoming item on success. A refusal leaves the caller holding the item and the list. `list_pop_front` and `list_pop_back` transfer the item out. An empty list refuses the pop and leaves the output vacant. |
| Read through a shared view | `list_front` and `list_back` lend the corresponding item and refuse on an empty list. `list_len` returns the count. `list_is_empty` returns a `bool` you can use in a condition. |
| Test membership | `list_contains(&list, &key)` returns `true` on the first match in forward order and `false` if there is none. Both inputs are shared. [Query with a live iterator and resident](tests/collections/list_membership.vive) |
| Join or split | `list_append` transfers the donor's elements in order and leaves the donor empty. `list_split_off` keeps the prefix before an index and returns the suffix starting there. Refused allocation or an invalid split preserves the original sequences. |
| Reuse or release storage | `list_clear` drops disposable elements from front to back and keeps the arena for refill. `list_drop` destroys a disposable list. If elements require explicit settlement, transfer them out first, then call `list_release_empty`. An early release returns the list on refusal. |

Run `./vive coverage core/std/linked_list.vive list_append` to read the
[Reference guarantee](../design/checked-declarations.md#check-proof-coverage)
for the generic declaration. Its instruction bound grows with the shorter list.

## Edit at a cursor

`list_cursor` takes the list. Pass `0` to start at the front or `1` to start at the back. `list_cursor_step` takes a direction on *each* call, so a walk can reverse while positioned on a node. Stepping past either end takes the refusal exit with an exhausted cursor. Further steps stay exhausted. `list_cursor_close` returns the list at any position.

| At the current node | Result |
| --- | --- |
| `list_cursor_current` | Borrow the item through a cursor view. End the loan before stepping, closing or editing. An exhausted cursor has no current item. |
| `list_cursor_insert` | Set `before` to `1` to insert before the node or `0` to insert after it. The cursor stays on its node. At exhaustion, inserting before appends and inserting after prepends. |
| `list_cursor_remove` | Take the item and move to its successor. Removing the last node leaves the cursor exhausted. |
| `list_cursor_open` | Receive the item and a visit that holds the list. Return the edited item or a replacement of the same type through `list_visit_close` to recover the cursor on that node. |

The [payload client](../bench/linked-list/payload.vive) opens, edits and closes each visit before stepping. The [resource client](../bench/linked-list/custody.vive) uses elements with explicit settlement obligations.

## Iteration

Each iterator can advance from either end. The two ends share one remaining count, so alternating ends visits each element once.

| Access | Step | Finish |
| --- | --- | --- |
| Shared | Open `list_iter` with a shared list view. `list_iter_next` and `list_iter_next_back` return references tied to that view. `list_iter_len` gives the remainder. | Drop the iterator. Returned references can outlive the iterator while the original view remains live. See [borrowed iteration](borrowed-iteration.md). |
| Mutable | `list_iter_mut` takes the list. `list_iter_mut_next` and `list_iter_mut_next_back` yield a visit and one owned item. `list_iter_mut_put` restores the edited item or a replacement before either end can advance. `list_iter_mut_len` reads the remainder. | After restoring the item, `list_iter_mut_close` returns the whole list, including any edits. See the [mutable client and checks](../bench/linked-extract/README.md#double-ended-mutable-iteration). |
| Consuming | `list_into_iter` takes the list. `list_into_next` and `list_into_next_back` transfer owners out. `list_into_len(&iter)` counts the remaining residents through a shared loan. | `list_into_remaining` returns the arena with its surviving nodes in constant time. `list_into_release_empty` releases empty storage or returns the nonempty iterator for retry. Settle or transfer any resource you take. |

## Lazy extraction

`list_extract_if` starts a forward walk. `list_extract_next` gives you the current item and a visit. Inspect or mutate the item, then choose how to continue.

- `list_extract_keep` returns the item to its node and advances.
- `list_extract_take` unlinks the node and advances. You already own the item. Both decisions use the existing arena.
- Between visits, `list_extract_close` returns the list with the unvisited suffix intact. To stop *during* a visit, return the current item through `list_visit_close`, then call `list_cursor_close`. This preserves edits made before stopping. [Predicate and early-stop checks](../bench/linked-extract/README.md)

## Storage and costs

Each live node has a typed slot and two link words. The list keeps the handles private and reuses freed slots. Cursor steps, pops and removal at a cursor take constant time. Insertion takes amortized constant time. Geometric growth can relocate the arena in time proportional to its capacity while preserving the owned payloads.

Splitting at zero or appending to an empty receiver exchanges arena owners in constant time. An interior split moves the shorter partition. Appending two nonempty lists moves the shorter sequence and may resize the larger arena. Growth happens before transferring any element. Rust's `LinkedList::append` links independent node chains in constant time. [Sequence, custody and clear checks](../bench/linked-list/README.md) · [Shared lifetime checks](../bench/shared-iteration/check.py) · [Consuming ownership checks](../bench/linked-list/into_check.py) · [Recorded traversal timings](../bench/linked-list/ITERATION.md)
