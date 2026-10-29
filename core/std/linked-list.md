# Linked list

Import `linked_list.vive` for a generic doubly linked `LinkedList<T>`. A live node contains one typed element and two word links. The root and every node handle are private. Freed slots can be reused by either end or by a cursor insertion. Growing storage can relocate the arena; it preserves the original owned payloads.

| Operations | Behavior |
|---|---|
| `list_init`, `list_len`, `list_reserve` | Create an empty list with a requested capacity, read its length, or reserve space for at least a given total length. |
| `list_push_front/back`, `list_pop_front/back` | Insert or transfer an element at either end. Failed insertion returns the list and incoming element. |
| `list_front`, `list_back`, `list_len_ref` | Read either end and the length from the same shared list. An empty list has no end element. |
| `list_cursor_current` | Borrow the resident at a live cursor without moving it. An exhausted cursor has no current element. End the loan before stepping, closing or editing the cursor. |
| `list_contains` | Compare a structural search key with each resident in forward order. The caller keeps the query. |
| `list_cursor`, `list_cursor_step`, `list_cursor_close` | Open at the front or back, move one link in either direction, or recover the list. A step past an end returns an exhausted cursor. Further steps stay exhausted. |
| `list_cursor_insert`, `list_cursor_remove` | Insert before or after the current node without moving the cursor. Removal transfers that node's element and moves to its successor. Before an exhausted cursor, insertion appends. After it, insertion prepends. |
| `list_cursor_open`, `list_visit_close` | Take the resident element with a visit, inspect it or replace it, then return a value of the same type to recover the cursor. The list cannot be used while the visit is open. |
| `list_append`, `list_split_off` | Append a donor in order, leaving it empty, or split at an index. Allocation refusal occurs before element transfer. An index beyond the length returns the original list. |
| `list_drop`, `list_release_empty` | Drop a list of disposable elements, or release empty storage after explicitly settling resource elements. |

Cursor steps, pops and removal take constant time. An insertion takes amortized constant time with geometric arena growth. A resize takes time proportional to the backing capacity. Splitting at zero or appending to an empty receiver exchanges arena owners in constant time. A general split moves the shorter of its prefix and suffix. Appending two nonempty lists transfers the shorter list and can resize the larger arena. Rust’s `LinkedList::append` can link independent node chains in constant time. [Behavior and custody checks](../bench/linked-list/README.md)

## Iteration

`list_iter` creates a shared `ListIter<T>` tied to its incoming list view. `list_iter_next` and `list_iter_next_back` return resident references in logical order across arena reuse. Both ends share one remaining count. A caller may keep an item and another iterator live over the same view. Dropping either iterator leaves the resident elements in the list. [Shared iteration source](linked_list.vive) · [Rust order, faults and lifetime checks](../bench/shared-iteration/check.py)

Import `list_into_iter.vive` for `ListIntoIter<T>`. Each successful `list_into_next` or `list_into_next_back` transfers one owned element to the caller, and `list_into_len` gives the exact remainder. `list_into_remaining` returns the original arena and surviving nodes in constant time. `list_into_release_empty` preserves a nonempty iterator on refusal. Elements with an outstanding obligation require explicit settlement or transfer. [Consuming iterator](list_into_iter.vive) · [Allocation, disposal and Rust comparisons](../bench/linked-list/into_check.py)

For setup-only, repeated shared traversal, and consuming workloads, see the [matched Rust and C++ timings](../bench/linked-list/ITERATION.md).


## Lazy extraction

Open a forward walk with `list_extract_if`. Each `list_extract_next` moves the current element to the caller and returns its visit. After inspecting or mutating the element, `list_extract_keep` restores it at the same node and advances. `list_extract_take` unlinks the node, advances to the successor and leaves the caller holding the element. Neither decision allocates. A later insertion may reuse the freed slot.

`list_extract_close` returns the list with its unvisited suffix intact. If a predicate stops while holding an item, `list_visit_close` restores its current value and `list_cursor_close` returns the list. This also preserves a mutation made before the predicate stopped. Rust performs the predicate call and early iterator drop implicitly. [Exact Rust and ownership replay](../bench/linked-extract/README.md)
