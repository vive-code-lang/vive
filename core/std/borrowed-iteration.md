# Borrowed collection iteration

Use a borrowed iterator to inspect elements in place and keep the collection. Open a shared view, construct a position from it, and pass that same view on every step. The position determines which resident comes next. The view determines how long a returned reference is valid.

## Walk a bounded set

After [building Core](../README.md#try-it), run the [bounded clone example](../spec/examples/ordered-iterator-clone.vive) from the repository root.

```sh
./vive check-exe core/spec/examples/ordered-iterator-clone.vive
./vive run core/spec/examples/ordered-iterator-clone.vive
```

The first command checks the entry and both exits. The second prints `{"status":"ok","result":45}`. The example builds the set `{2, 4, 5, 7}` and opens the range `[3, 7)`. The lower flag `0` includes 3 and the upper flag `1` excludes 7. The two matching keys are 4 and 5.

1. `ref.local root tree` opens the shared set view. Once the range is open, the caller releases the two bound references. The position still borrows `root`.
2. `btree_set_range_try_clone` makes a second position over `root`. The original reads 4 from the front. Its clone reads 5 from the back. The positions advance independently.
3. The program drops both positions, then reads the two resident references to compute `4 × 10 + 5`. It releases the references before dropping `root` and then the tree. The refusal labels release the objects live at the failing step.

## Walk packed rows

In a package, keep the imports in the examples below and add
`std = { modules = ["segments"] }` under `[dependencies]`.
Use [`Segments`](segments.vive) when one sequence holds the elements
and another holds a length for each row. Supply an indented block that
receives the index and a view of the row.

<!-- vive:check -->
```vive
import std.segments (Segments)

pub fn peak_sum(data:word[], sizes:u32[]) -> total:word
  sum := 0
  expand Segments i row data sizes
    if row.len == 0 continue
    high := row[0]
    for item in row
      high = max(high, item)
    sum += high
  return sum
```

For lengths `[2, 0, 3]`, the shared rows start at 0, 2 and 2.
The empty row reaches the body too. The loop advances the offset
before the body, so `continue` or changing the current length does
not shift the next row. If a length exceeds the remaining input,
opening that row fails. Unused trailing elements are allowed.
[Run the example with editable lengths](../tests/integration/packages/record-client.vive)

## Compare aligned chunks

`Chunks` gives you a start and a count for each block of up to `width`
items. Use those coordinates to visit the same positions in two views.

<!-- vive:check -->
```vive
import std.segments (Chunks)

pub fn changed_blocks(left right:bytes, width:word) -> result:word
  guard left.len == right.len
  changed := 0
  expand Chunks left.len width first count
    if left[first,count] != right[first,count] then changed += 1
  return changed
```

For ten bytes and width four, the pairs are `(0, 4)`, `(4, 4)` and
`(8, 2)`. The loop captures the length and width once. An empty range
visits zero chunks, including when the width is zero. Width zero causes
refusal before the first visit to a nonempty range.

Select `IndexedChunks` and use `expand IndexedChunks length width i first count` to get the
zero-based chunk index too. The largest index is
`(length - 1) / width`, so `i * width` is at most `length - 1`.
Adding the active count takes you at most to `length`. These bounds
hold even at `word.max`. [Boundary example](../tests/integration/packages/record-client.vive)

## Visit offsets and grid cells

Select `segments` when you need both a record number and its position
in a flat view. This example reads the first byte of each record.

<!-- vive:check -->
```vive
import std.segments (Offsets)

pub fn tag_sum(data:bytes, count stride:word) -> total:word
  sum := 0
  expand Offsets i pos count stride
    sum += word(data[pos])
  return sum
```

`Offsets` binds `pos` to `i * stride` for `i` in `0..count`.
Select `OffsetsFrom` and use `expand OffsetsFrom i pos base count stride` to start at `base`.
The loop reads the base and stride before each visit. It uses ordinary
checked arithmetic, and each access checks the view it uses.

For evenly spaced offsets, `expand ClipBlock n base stride width limit`
counts up to `limit` starts in the same aligned block as `base`.
It is also available on its own in [`block_steps`](block_steps.vive).
Omit `limit` to shorten an existing `n` in place. For example, with
`base = 11`, `stride = 2` and `width = 8`, at most three starts fit
(11, 13 and 15). Zero stride or width refuses, even for an empty prefix.
The count uses the distance to the block boundary, so that boundary may
exceed `word.max`. Check each absolute offset and any bytes read there
as usual.

Use `expand Grid row col rows cols` to visit a rectangle in row order.
The inner loop reads `cols` at the start of each row. A `continue` or
`break` in the body applies to that inner loop.

## Fill cells in order

Use the [segments module](segments.vive) to write a prefix or a
half-open interval. Both forms use the destination's element type and
evaluate the value at each position. Omit the value to write zeros,
as in `expand Fill dst dst.len`.

<!-- vive:check -->
```vive
import std.segments (Fill, FillRange)

pub fn fill_cells edit dst:mutbytes first stop:word
  expand Fill dst first 23
  expand FillRange dst first stop 37
```

With four bytes, `first = 2` and `stop = 5`, the result is
`[23, 23, 37, 37]`. The fifth write refuses. For a byte fill that
checks the entire range before writing, use
[`byte_fill(dst, first, count, value)?`](byte_ranges.vive).

Use `Append` from the same module to extend a prefix one cell at a time.

<!-- vive:check -->
```vive
import std.segments (Append)

pub fn emit edit dst:mutbytes edit used:word
  expand Append dst used 42
```

This writes `dst[used]` and then increments `used`. A full destination
refuses the write and leaves the count alone. Use a count that can
represent the full length. If the count overflows in checked arithmetic,
the write has already taken place.

## Choose a traversal

| Collection | Open with | What each step reads |
| --- | --- | --- |
| [Vector](owned-vector.md) | `vector_iter` | `vector_iter_next` and `vector_iter_next_back` share a half-open interval. `vector_iter_len` counts what remains. [Source](vector_iter.vive) |
| [Binary heap](../bench/heap-storage/README.md#shared-heap-iterators) | `heap_iter` | Both ends walk the backing array in heap order. `heap_iter_len` counts what remains. [Source](binary_heap.vive) |
| [Deque](owned-collections.md) | `deque_iter` | Both ends follow logical order through the wrap. The length counts unvisited elements. [Source](owned_deque.vive) |
| [Linked list](linked-list.md) | `list_iter` | Both ends follow private node links and maintain one remaining count. [Source](linked_list.vive) |
| [Hash map](owned-collections.md) | `map_iter`, `map_keys`, `map_values` | Pairs, [keys or values](map.md#borrow-keys-or-values) in bucket order, skipping vacancies. A cloned projection starts at the current position. The count includes only unvisited residents. [Source](owned_map_core.vive) |
| [Hash set](owned-collections.md) | `set_iter` | One borrowed key per occupied slot. The count excludes vacancies. [Source](owned_hash_set.vive) |
| [Ordered map or set](btree.md#shared-iteration) | `btree_iter`, `btree_set_iter` | Both ends in key order, with an exact remaining count. [Map](btree.vive) · [Set](btree_set.vive) |
| [Bounded map or set](btree.md#shared-set-ranges) | `btree_range` or `btree_set_range` | Choose inclusivity for each endpoint. Use the `_from`, `_to` or `_all` forms to omit bounds. The two ends stay exhausted after meeting. |
| [Directional map scan](btree.md#shared-iteration) | `btree_read_start`, `btree_read_from` | `btree_read_next` walks one search path forward or backward. For a single result, call `btree_bound` or `btree_set_bound`. |

The [deque](../bench/shared-iteration/deque.vive) and
[linked list](../bench/shared-iteration/list.vive) instantiate a
[shared example](../bench/shared-iteration/sequence.vive) that alternates
ends and records the remaining count. A second position lends the first
item. Even after both positions close, the example can read the item
because the shared view is still live.

## Define both steps together

Vector and heap iterators share the [`BufferIter` family](vector_iter.vive).
Each collection supplies its own position type, shared receiver, length and
indexed loan. The vector declares

```vive
instantiate BufferIter vector VectorIter buffer vec vector_len vector_get
```

The [`IterSteps` table](iter_steps.vive) pairs `next` with `0` and
`next_back` with `1`. Each row selects one direction during expansion.
A step borrows the item before advancing its endpoint. On refusal the position stays unchanged.

Pass the same view to every call. Use `heap_iter_next(view, edit pos)?`
to advance, `heap_iter_len(view, pos)?` to count and
`heap_iter_clone(view, pos)?` to open an independent position.
The [vector and heap example](tests/collections/intervals.vive) keeps
resident loans live across these calls.

For a single loan use `vector_get(view, i)?` or `heap_peek(view)?`.
The latter lends the maximum. `heap_as_slice(view)?` exposes all items
in heap order. A root guard lends its item with `heap_peek_mut_get(&guard)?`.
A retain cursor lends its next candidate with `heap_retain_item(&scan)?`.
End the loan before editing or consuming the guard or scan.

## Diagnose a loan error

A scoped type such as `VectorIter<T>@vec` names a particular view, including when a procedure returns the position on its error exit. Advancing the position with another view of the same type violates that contract. Check that the constructor and the step use the same view. Before mutating the owner, end the position, every outstanding item loan and the view itself. [Scope rejection checks](../bench/scoped-records/check.py) · [Rejected root substitution](../bench/btree-iteration/incompatible-owner.vive) · [Vector client retaining an item across steps](../bench/scoped-records/walk.vive)

The checker verifies the association statically. Generated code passes the view alongside the position, without storing an anchor pointer inside the iterator. The declaration query reports the anchor type and the formal’s `loanFrom` view. An owning host export rejects a freestanding scoped position because it needs a live Vive view. The host fixture exercises a word-only position and an exportable control with its anchor removed. [Checker](../Vive/Core/Check.lean) · [Declaration query](../design/checked-declarations.md) · [Host export check](../bench/scoped-records/check_host.py)

A read of one mutable child can stay live while you edit its disjoint sibling. If the write overlaps the read, the diagnostic names the borrowed child and the view holding the loan. The final parentheses identify your procedure, the label or instruction number, and the operation Vive checked. [Clone into a disjoint child](../bench/clone-from-slice/README.md#clone-directly-into-a-mutable-child)

## Checking the implementations

From `core/`, use the [pinned Lean toolchain](../README.md#try-it), Python, a C compiler with sanitizer support and Rust for the comparison drivers. Build the default targets and `nativeOwn` once, then select the driver for the behavior you changed.

```sh
lake build
lake build nativeOwn
```

| Change | Check from `core/` |
| --- | --- |
| Position moves, root substitution or outstanding loans | `python3 bench/scoped-records/check.py --sanitize` |
| Owning host export | `python3 bench/scoped-records/check_host.py` |
| Remaining length, alternating ends, early close, allocation refusal or disposal | `python3 bench/shared-iteration/check.py --sanitize` compares returned map and set rows with Rust independently of bucket order. |
| Single-result tree bounds | `python3 bench/btree-bounds/check.py --sanitize` |
| Ordered map ranges | `python3 bench/btree-bounds/range_check.py --sanitize` compares traversal histories with Rust. Add `--set` for set ranges or `--directional` for a one-path reader. |

The [auxiliary store example](../bench/btree-bounds/aux.vive) walks either reader from the first possible key until the kind or prefix changes. Each step borrows a resident pair. Its callback counts the terminal row even if the destination is short. A short write leaves that row out, while requested cancellation includes it in full.

Build the release `MemoryNodeStore` control from DefraDB Rust revision `76e33a06` and pass its path to `aux_full_check.py` with `--oracle`. The default entry uses the directional reader. `--entry aux_scan_range` selects the double-ended range. The driver compares callback keys, payloads, destination contents and cancellation results. [Oracle builder](../bench/btree-bounds/build_oracle.py) · [Callback check](../bench/btree-bounds/aux_full_check.py) · [Prefix benchmark](../bench/btree-bounds/aux_study.py)

The [benchmark driver](../bench/shared-iteration/perf/measure.py) times
construction, optional deletion or rotation, a chosen number of full
passes and disposal. The [deque](../bench/shared-iteration/perf/deque.vive)
compares a borrowed iterator with indexed loans. The
[map and set](../bench/shared-iteration/perf/hash.vive) compare borrowed
iterators with physical bucket scans. Zero passes measure setup and disposal.

From `core/`, run `python3 bench/shared-iteration/perf/measure.py --out NEW_PRODUCTS`
to build both Vive traversals and Rust in one executable. The driver
checks their digests against an independent calculation and replays
small cases through Reference. To time those products, run the same
command again with `--cpu N`, choosing a CPU available to the process.
