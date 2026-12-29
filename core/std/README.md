# Standard library

Start with [Select a standard module](modules.md) for byte and word operations and generic collections. A file, a package and the installed wheel all import the same checked declarations. The guides below cover specialty algorithms, resource policies and host calls.

## Choose an operation by custody

Use `vive guide std` for runnable examples. Follow the module's
declaration on **both** exits. In `std.map` the naming convention is:

| Operation | Success | Ordinary refusal |
| --- | --- | --- |
| `get` | Borrow the resident value; end the loan before editing | No value for this key |
| `copy` | Return an independent copy when permitted | No value for this key |
| `remove` / `remove_entry` | Transfer the value / the key and value | No entry removed |
| `put` | Insert or replace the value, keeping a resident key | Return both offers |
| `try_insert` | Insert a new entry | Return both offers, including on a duplicate |
| `insert_if_absent` | Return 1 on insertion, or discard the offers and return 0 on a duplicate | Return both offers |

`std.owned_hash_map` uses `map_get`, `map_copy` and `map_put`.
Do not infer permission to copy or discard, iteration order, or a
missing-key sentinel from the spelling alone.

## Inspect the library

When updating a draft program, [check library predicates](../../docs/migration.md#check-library-predicates)
and the workers they select.

Use [native storage and floating-point scopes](native-services.md) for mapped files, private pages, POSIX mutexes, lazy shared bytes and calls that restore the thread’s floating-point environment.

Run `vive signature std.fold` with an installed wheel or
`./vive signature std.fold` in the checkout
to see the library's procedures and templates. Add `--entry ViewFold`
to [inspect its arguments and invocation](../../surface/BUILDING.md#inspect-a-call).

Use [ordered field operations](../../surface/SYNTAX.md#visit-and-copy-record-fields)
to copy selected fields or pass their names and values to a visitor.

The [collection example](../../surface/SYNTAX.md#build-a-record-that-owns-several-collections)
uses `Acquire` for one owner and `AcquireAll` for a list of owners or
the fields of a record. `AcquireEmpty` starts buffers and slot stores
of different types at zero capacity. If a later acquisition fails, earlier owners
are released in reverse order.

[`EachBit`](bit_indices.vive) visits the set bits of an unsigned mask
in ascending order. It reads the mask once into a word, so the body
can change the original. `DrainBits` and `ScanBits` consume a word in
place. All three require an indented block. `DrainBits` clears each bit
before the block runs. `ScanBits` clears it afterward, so a `break`
leaves the current bit set and a `continue` can revisit it indefinitely.

In the same module, `low_mask(count)` sets the first `count` bits. It
returns the full word for counts of 64 or more. Use
`wrapping_low_mask(bit)` for a position within a word. Position 64
wraps to zero. `low_bit(mask)` isolates the lowest set bit,
`clear_low_bit(mask)` removes it, and `has_single_bit(mask)`
returns `true` for a nonzero power of two. Use it directly in an `if` or
`guard`. Write `word(has_single_bit(mask))` for a numeric flag.

To repeat a bit pattern across a word, divide `word.max` by the
lane’s mask and multiply by the pattern. This example tests whether
any of four packed signed 16-bit integers is negative.

<!-- vive:check -->
```vive
pub fn any_negative(packed:word):bool
  static signs := word.max / i16.bit_mask * word(i16.msb_mask)
  return (packed & signs) != 0
```

The lane width comes from the type. The compiler checks that the
pattern fits and substitutes `0x8000800080008000` for `signs`.
[UTF-8 validation](utf8.vive) uses both byte and two-byte patterns.

Use [`Segments`](borrowed-iteration.md#walk-packed-rows) to traverse
a flat sequence as rows of different lengths without copying them.
For fixed widths, visit corresponding positions in two views with
[`Chunks`](borrowed-iteration.md#compare-aligned-chunks).
[`Offsets` and `Grid`](borrowed-iteration.md#visit-offsets-and-grid-cells)
give you the indices for strided records and rectangular grids.
To [fill cells in order](borrowed-iteration.md#fill-cells-in-order),
use `Fill` or `FillRange` from the same module. `Append` writes one
cell and advances a count after the write succeeds.

See [in-flight work and pool reservations](in_flight.md) to keep an owner alive across retries and return unused items after completion.

See [how to select a native checksum or digest](../design/packages.md#select-a-native-standard-module)
when a package needs the instruction-based implementation.

## Follow an owned value

Build the compiler with the [Core setup](../README.md#try-it). From the repository root, run the [deque and map example](../examples/owned-collections.vive).

<!-- vive:run -->
```sh
./vive run core/examples/owned-collections.vive
```

```json
{"status":"ok","result":42}
```

In `main`, a packet starts with the ID 7 and an owned payload containing 35. The queue takes the packet. Opening an entry transfers the packet to the caller and holds the queue in a ticket. The caller adds the ID to the payload, then closes the ticket with the edited packet. Popping transfers it out of the queue. The map stores the packet under key 7, and a lookup reads the payload, now 42. [Collection operations and exits](owned-collections.md) · [Returning a borrowed field](map.md)

In `queue_edit`, two `using on fail` scopes cover `deque.push_back`. A refusal drops the queue and the packet because the caller still owns both. On success, the caller needs to open or pop the packet to access its payload again.

## Add a module to a program

Save a complete example as `example.vive` and run
`./vive check example.vive` from the checkout root. With an installed
wheel, use `vive check example.vive`.

`import std.byte_translate (byte_lookup_rows)` selects a worker from
the installed SDK. Use `import "./std/byte_translate.vive" as local`
for a file beside your program. In a package, keep the SDK imports
and select the same modules under `[dependencies]`.

`import std.map as table` exposes `table.Map`, `table.get_bytes` for a loan and `table.copy_bytes` for an independent value. Use `import std.set as members` for a set of keys. [Map client](../tests/integration/typed_modules/std_map.vive) · [Build and run a package](../design/packages.md)

```toml
[dependencies]
std = { modules = ["map", "format", "os", "sync"] }

[native]
trust = ["std@1/os.vive", "std@1/sync.vive"]
```

This example requests maps, formatting, OS operations, and synchronization. The root package grants native authority to the OS and synchronization providers. A dependency that requests a module relies on the root for that grant. Follow the [file and process guide](os.md) or [task guide](sync.md) for a client that uses each provider.

## Translate bytes with a lookup table

If a function of one byte is known at compile time, write it as a
procedure with `tabulate 256`. Call it directly, even inside a loop.
The [pixel decoder](../examples/byte_pixels.vive) returns a record this way.

For a table supplied at runtime, use the following byte-view operations.

Call `byte_translate(src, table, dst)` with two `bytes` inputs and
a `mutbytes` destination. For each source byte `b`, the result is
`table[b]`. A table with 256 entries covers every byte. A shorter table
works until the first missing entry. On a missing entry or a short
destination, the call refuses and keeps the prefix already written.
An empty source succeeds. The two inputs may overlap, but neither may
overlap the destination.

Use `byte_lookup(src, table, width, dst)` for a table of
little-endian cells. The width is 1, 2, 4 or 8 bytes. Each source byte
selects one complete cell. The call retains all preceding cells when
the table or destination ends early.

`byte_lookup_rows(src, table, width, rows, count, pitch, dst)`
reads `rows` windows of `count` byte indices. The first begins at byte
zero and each subsequent window starts `pitch` bytes after the previous
one. A zero pitch reuses the first window. The output packs all rows
consecutively. The operation checks the source layout and then each output
window before translating that row. An empty grid succeeds.

If you have the whole grid, pass it in one call. The
[portable loop](byte_translate.vive) selects the cell width once for a complete pitched grid
and applies the same cell assignment to each row. A short destination
preserves the previous rows. A missing table cell preserves all the
preceding cells, including those in the current row.

A caller can keep the layout in a record. In this example, `..shape`
supplies the four layout inputs by name. The call widens the smaller
unsigned fields to words. It borrows the record and both byte inputs.

<!-- vive:check -->
```vive
import std.byte_translate (byte_lookup_rows)

places: word
pub record Grid repr C width:u8 rows count:u32 pitch derive copy forget
pub fn decode src table:bytes shape:&Grid dst:mutbytes
  byte_lookup_rows(src, table, ..shape, dst)
```

With two three-byte rows and a pitch of five, the call reads indices at
offsets 0–2 and 5–7. If each table cell is two bytes wide, it writes
12 contiguous bytes.

You can write `byte_lookup_rows(..shape ..)` here. For each input,
the compiler first looks for a field on `shape`. The last `..` lets it
borrow `src`, `table` and `dst` from the caller. If you have a separate
`limit` for the number of indices per row, write
`byte_lookup_rows(..shape .., count: limit)`. That explicit argument
wins over `shape.count`.

To decode several windows, borrow each job and name its fields for
the duration of the loop. The two slices select the source and output
windows. Between them, `..` supplies `width`, `rows`, `count` and
`pitch` from the current job.

<!-- vive:check -->
```vive
import std.byte_translate (byte_lookup_rows)

pub record Job repr C origin extent offset capacity:word width:u8 rows count:u32 pitch:word derive copy forget
pub fn decode src table:bytes dst:mutbytes jobs:Job[]
  for job(..) in &jobs
    byte_lookup_rows(src[origin,extent], table, .., dst[offset,capacity])
```

Jobs run in order. If a later call refuses, the earlier writes remain
visible. [Collection loops](../../surface/SYNTAX.md) also let you select
individual fields to avoid a name collision.

To write your own loop across several byte grids, use
[`ByteWindows`](../../surface/SYNTAX.md#visit-a-collection).
Give each stream its own width and pitch. The [lookup loop](byte_translate.vive)
uses it to read from padded rows and write contiguous cells.

Choose one provider for the three operations. Both can translate adjacent
rows as one span when the source and destination windows fit. The portable provider
uses checked indexing. The native provider reuses the table across rows
on AVX-512 (VBMI for byte results, BW for halfwords, F for words) and
uses ARM NEON for byte rows. It selects the checked loop for other
widths, machines and incomplete windows. For cells wider than one byte,
it tries the native grid once. If that fails, each row uses the same
checked lookup as a single span. The root package grants
`asm:std@1/native/byte_translate.vive` to enable native instructions.
[Portable provider](byte_translate.vive), [native provider](native/byte_translate.vive),
[package configuration](../design/packages.md#select-a-native-standard-module).

### Reconstruct interleaved samples

Import `channel_step` and `channel_scan` from
[`std.channel_scan`](channel_scan.vive). Bind `channel_step<P>` to a
function with `val left above corner:word` and `edit sample:word` inputs.
Call `channel_scan<P>(src, row, count, channels)` to reconstruct the first
`count` bytes in `row` using the samples from `src`.

The scan visits one channel at a time. `above` is the byte about to be
replaced. `left` and `corner` are the preceding output and preceding
`above` in the same channel. Both start at zero. The final group can be
incomplete. A zero channel count or a short view refuses before any
write. If a step refuses, earlier writes remain visible.
See the [rolling and refusing policies](../tests/integration/channel_recurrences/rows.vive).

### Prefetch a later read

Use `prefetch_read(bytes)` from `native/prefetch` when a batch of
lookups computes addresses well before it reads their bytes. With the
grant `asm:std@1/native/prefetch.vive`, the first byte of a nonempty
borrow selects a cache line for a read hint on x86-64 and AArch64.
Empty borrows and other targets complete without issuing a hint.
Keep the ordinary load when the batch consumes the lookup.
[Provider](native/prefetch.vive)

### Visit indexed runs across rows

`IndexedRowRuns` in [`strided_range`](strided_range.vive) visits columns `0, run, ...`
below `width` in each row. It binds the offsets and evaluates the dimensions
once. Choose three local names for the row, column and
`origin + row * pitch + offsets[column]` modulo 2^64. This example
gathers the first byte of each run into the corresponding output column.

<!-- vive:check -->
```vive
import std.strided_range (IndexedRowRuns)

pub fn gather_starts(edit dst:mutbytes, src:bytes, offsets:i64[], origin rows pitch width run:word)
  expand IndexedRowRuns offsets origin rows pitch width run row col at
    dst[row * width + col] = src[at]
```

Keep the signed offset table read-only throughout the walk. On multiple
rows, `offset_progression` checks the sampled entries once. A complete
arithmetic progression gives the starting displacement and step to reuse
across rows. Irregular and short tables take checked reads in order, so
a missing entry stops after the preceding visits. A nonempty walk
requires a positive run length.

In a package, select `std = { modules = ["strided_range"] }` under
`[dependencies]`. The [row traversal example](../tests/integration/packages/record-client.vive)
uses negative offsets to visit each row from right to left.

Trailing `indexed` and `stride` arguments select the displacement. Pass
`0 stride` to use `column * stride` as the displacement without reading
the table.

### Transpose strided matrices and packed panels

Select `transpose` for checked cell copies or `native/transpose` for an
implementation that also uses x86 or AArch64 vector instructions. The native provider
needs the grant `asm:std@1/native/transpose.vive`.

`transpose_matrix(dst, src, dp, sp, rows, columns, size)` reads
a rectangle of 1-, 2-, 4- or 8-byte cells. Source rows begin `sp` bytes
apart and destination rows begin `dp` bytes apart. Cell `(row,col)` moves
to `(col,row)`. The operation visits source columns from left to right
and rows within a column from top to bottom. On a short window, it
refuses and retains the complete cells preceding the first failed access.
This order also determines the last write for overlapping output rows.

For example, to split an image with four one-byte channels per pixel,
make each pixel a source row. Call
`transpose_matrix(channels, pixels, count, 4, count, 4, 1)`
for `count` pixels. The first `count` bytes of the result hold the
first channel, and so on. The [installed example](../../python/smoke.py)
combines this operation with a lookup table.

To pack those planes back into pixels, swap the row and column counts
and both pitches. Call
`transpose_matrix(pixels, channels, 4, count, 4, count, 1)`.
The native provider can pack 2, 3, 4 or 8 byte planes into consecutive
records. Set `sp` to the distance in bytes between the starts of the
planes, including any padding. For two or three byte channels, the
same traversal can separate pixels when a native block does not fit.
A single packed row or column copies contiguously for all four cell sizes.

For records with two or four fields, set `sp` to the full record size
and `columns` to the number of leading fields to copy. For example,
`transpose_matrix(channels, pixels, count, 4, count, 3, 1)`
separates the first three of four byte channels. The native provider
can read complete records in blocks and write just the selected fields.
The checked path handles a short final record with missing fields.

The native operation also separates packed records of 3, 6 or 12
columns up to 12 bytes per record. For example, twelve byte columns
and three four-byte columns use the same 12-byte input stride. The
provider uses NEON on little-endian AArch64 and AVX2 on x86-64.
For twelve columns it uses AVX-512 VBMI when available. Each output
column needs at least 16 bytes for vector processing.

For byte matrices with at least 16 rows and 4 columns, NEON and AVX2
can also transpose tiles of 16 rows by 4, 8 or 16 columns without a
scratch buffer. Both pitches may include padding. The final tiles can
repeat cells within the rectangle.
Short windows and overlapping output rows use the checked column traversal.

The native provider exposes `transpose_strips` with the same arguments
for callers that publish intermediate results by strip. On x86-64 with
SSE2 or little-endian AArch64 with NEON, it transposes 2-, 4- or 8-byte
cells with at least eight columns and at least 16 bytes per column.
It visits blocks of rows from top to bottom and fitted eight-column
strips from left to right. The final block or strip can overlap the
previous one to cover an edge. The call refuses for unsupported
shapes, a missing target or the first incomplete strip. The caller
keeps all completed strips. When destination rows overlap within a strip,
the provider writes successive 16-byte pieces of each row. To follow a
refused strip traversal with a column traversal, select `transpose_api`
as well and instantiate
`MatrixTranspose(copy, [2,4,8], [transpose_strips])`. If both traversals
refuse, the destination retains the completed strips along with the
subsequent column prefix. Calling `transpose_matrix` alone retains
only its column prefix.

On little-endian NEON, `transpose_bands` handles fitted matrices of
two-, four- or eight-byte cells. It checks that both windows fit and
the destination rows are disjoint before writing. It separates packed
pairs or groups of four fields, or transposes a band of rows across
all columns. A refusal preserves the entire destination. Use
`[transpose_strips transpose_bands]` to combine both providers in
`MatrixTranspose`.

`load_transposed_panel(dst, src, first, layout)` reads selected
columns from complete groups of input rows. The window `dst` holds one
row per selected column. Each row receives as many transposed cells as
will fit, followed by zeros. A cell contains a square of items in row-major
order. Transposition exchanges the two axes within that square as well.
The first source column is `first` and the number of columns is
`dst.len / layout.output_pitch`.
[TransposedPanels](transpose_api.vive) passes `dst`, `src`, `first` and
`layout` to its transfer fragment in that order. The remaining inputs
of `CopyPanel` and `TryPackedPanel` are forwarded by name. Both providers
use `ColumnPanelLayout`.

| Field | Meaning |
| --- | --- |
| `item_bytes` | Bytes per item, 1, 2, 4 or 8 |
| `tile_side` | Items per side of a square cell, 1, 2 or 4 |
| `input_pitch`, `output_pitch` | Bytes per input row and per output row |
| `group_rows`, `group_pitch` | Input rows per group and bytes per group, including padding |

For example, `ColumnPanelLayout(2, 2, 128, 256, 1, 128)` describes
2×2 halfword cells in contiguous 128-byte input rows. A 2 KiB output
receives eight columns, each with room for 32 cells. Incomplete trailing
input groups are skipped. The destination and source must be disjoint.
The [shared operations](transpose_api.vive) define the layout and bounds
for both providers. In the [native provider](native/transpose.vive),
`ExchangeRows` generates the register pairs for each pass. `ExchangePair`
selects the x86 or Arm instructions that swap one row bit with one
column bit. In the x86 byte strips, `operand scratch src dst rows`
lets the loop advance the two addresses and count down the rows
without changing the borrowed views. See [assembly operands](../tools/native.md).

## Choose a guide

| What you need | Where to start |
| --- | --- |
| Compress SHA blocks or compute a FLAC checksum | [SHA compression](#compress-a-sha-block), [incremental MD5](../bench/md5/README.md) |
| Index borrowed names by encounter order | [Byte index](map.md#assign-ordinals-to-borrowed-byte-strings) |
| Keep ordered byte keys and typed payloads | [Byte pool](map.md#keep-keys-and-typed-payloads-in-encounter-order) |
| Look up a key and borrow a field | [Generic maps](map.md) |
| Move or edit values in a collection | [Vectors](owned-vector.md), [deques and hash collections](owned-collections.md), [linked lists](linked-list.md), [ordered maps and sets](btree.md) |
| Keep several queues of the same rows | [Slot links](linked-list.md#keep-several-orders-over-the-same-rows) |
| Recycle stable row IDs after an edit | [Slot pools](linked-list.md#reuse-stable-row-ids) |
| Swap a field with another live value | [Generic swap](owned-vector.md#exchange-two-live-values) |
| Walk a collection without copying it | [Borrowed iteration](borrowed-iteration.md), [slice operations](coverage/SLICE.md) |
| Take items from either end and recover the rest | [List](list_into_iter.vive) and [deque](deque_into_iter.vive) share the six [consuming iterator operations](into_sequence.vive) |
| Iterate over keys or values and recover the remaining pairs | [B-tree](btree.vive) and [hash map](owned_map_core.vive) share the rules for [key and value projections](map_projections.vive) |
| Work with text, numbers, or bytes | [UTF-8 and UTF-16](coverage/TEXT.md), [byte buffers](owned-vector.md#copy-bytes-into-a-fresh-buffer), [numeric and byte primitives](primitives.md), [packed words](packed-words.md), [word collections](word-collections.md) |
| Generate reproducible pseudorandom numbers | [Philox4x32-10](#generate-a-philox4x32-10-block), [SplitMix64](#mix-a-splitmix64-state-word) |
| Read or write a data format | [Decimal, JSON strings, and binary frames](serialization.md) |
| Pass behavior to a library | [Associated types, callable state, and dispatch](accumulate.md) |
| Borrow an inline or allocated workspace | [Temporary rows](#borrow-temporary-rows) |
| Choose a storage layout | [Fixed integers and ranges](../tests/integration/integers/README.md), [arrays and boxes](../tests/integration/objects/README.md), [object views](../tests/integration/object_views/README.md), [allocators](../tests/integration/allocators/README.md) |
| Use files, TCP, clocks, arguments, or processes | [Host operations](os.md) |
| Take, edit and put back an owned item | [WithSlot](slot_state.vive), [UpdateSlot](acquire.vive), [success and refusal](../design/packages.md#keep-private-state-between-c-or-c-calls) |
| Insert into a vacant slot or replace a move-only item | [Insertion and refusal](../design/packages.md#keep-private-state-between-c-or-c-calls), [slot_state](slot_state.vive) |
| Borrow or temporarily take one field while its row stays in the table | [Option](option.vive), [example with refusal and restoration](../tests/integration/objects/storage.vive) |
| Store a success value or an error for later inspection | [Result](result.vive) |
| Move a holder without relocating its item | [Resident](#keep-an-optional-item-at-a-stable-address) |
| Join tasks or share data across threads | [Tasks, cancellation, shared owners, and atomics](sync.md) |
| Exchange messages, publish a value, or settle a transaction | [Resource protocols](resource.md), [runnable clients](../examples/README.md#resource-libraries) |

### Keep both outcomes in one value

Use `Result<A,E>` when you need to store a tagged value and inspect it
later. A function can return either `Ok(value)` or `Err(error)` on its
success exit. An ordinary call propagates refusal. On success,
match the tag yourself. Copying or forgetting the variant requires
the corresponding permission for both payload types.

<!-- vive:check -->
```vive
import std.result (Result)

fn divide(n d:word):Result<word,word>
  if d == 0
    return Err(n)
  return Ok(n / d)

pub fn quotient_or_input(n d:word):word
  answer := divide(n, d)
  match answer
    Ok(q) => return q
    Err(original) => return original
```

### Keep an optional item at a stable address

Choose [Option](option.vive) when the optional payload can move with
its container. Use [Resident](resident.vive) for an optional heap cell.
Both start empty with `..0`. Moving a populated resident keeps the
item at the same address. A live loan still restricts moves and edits.

<!-- vive:check -->
```vive
import std.resident (EditResident, Resident, resident_install, resident_remove)

methods resident_install as install, resident_remove as remove
pub record Counter repr C value:word derive copy forget

pub fn increment(x:word) -> out:word
  using slot:Resident<Counter> := ..0
  slot.install(Counter(x))
  expand EditResident slot row
    row.value += 1
  item := slot.remove()
  return item.value
```

`install` needs an empty slot. It consumes the new item on either
exit and keeps any existing item if it refuses. `get` borrows the
item. `EditResident` needs a held item. It restores the slot with any
edits when the body finishes, returns early or refuses, including an
explicit `fail`. `remove` returns the owned item and empties the slot.
`clear` drops any item. Use `occupied` to test for one.
[Edit and refusal example](../tests/integration/objects/storage.vive)

## Collection algorithms

Choose by the result you need. A binary heap transfers the highest-priority element on pop. Sorted search gives a position relative to the supplied span. Range operations move residents within their original allocation. Stable sorting preserves encounter order among equal keys. [Compare the algorithms and their failure paths](COVERAGE.md#search-and-reorder-a-range)

[OrderedBound](ordered_bound.vive) takes a procedure name, a ring flag, a reader, a storage expression and an element parameter name. For example, `instantiate OrderedBound scan false slice.get data Item` declares `scan<Item>` with input type `Item[]`, as in [slice search](slice_search.vive). Supply a different input type as the final argument when using a custom reader. When calling `OrderedScan` directly, supply the element type after the storage expression or forward `T` with `..`.

[ScanBuckets and ScanQuery](hash_buckets.vive) take the key type as
their last input. Pass the type explicitly or forward `K` with `..`.

[ViewHeapSort](view_sort.vive) takes a tie policy. Use `HeapTies::KeepEqual`
to keep an equal parent or `HeapTies::MoveEqual` to promote the equal child.

### Walk an indexed heap

Use [`indexed_heap`](indexed_heap.vive) when cells store keys or IDs
in a layout you choose. This example replaces the minimum of a nonempty
heap in `rows[1]` through `rows[n]`. The vacant position moves down
until the replacement fits.

<!-- vive:check -->
```vive
import std.indexed_heap (DescendHeap)

fn less(left right:word):bool => left < right

pub fn replace_min edit rows:mutview<word> n value:word
  let i:word
  hole := 1
  expand DescendHeap 1 n hole i rows child less
    if value <= child break
    rows[hole] = child
  rows[hole] = value
```

Both walks take a static root index. Pass `0` for a heap starting at
index zero. `n` counts entries.
`DescendHeap` reads each child's key with `rows[i]` and calls
`less(sibling, child)` only when both exist. The body sees the chosen
index and key. To walk up, use `expand ClimbHeap 1 hole parent`.
In either walk, `break` leaves `hole` at its current position.

### Compare borrowed collections

Use [`slice_compare`](slice_compare.vive) to compare two sequences or
check their order. The windows can overlap and the elements stay in place.

<!-- vive:check -->
```vive
import std.slice_compare (slice_equal)

fn same_windows<T>(rows:T[], first second count:word):bool
  return slice_equal(rows[first,count], rows[second,count])
```

The call infers that `T` supports key equality. Lengths must match and
the first differing pair ends the comparison. Two empty slices are equal.
`slice_is_sorted(rows[..])` needs borrowed ordering, which can
use just the fields marked `order`. Marking a field for ordering does
not grant key equality. For prefix, suffix and containment tests, import
[`slice_match`](slice_match.vive), which also exports both queries. These predicates return `bool`, so you can
write `guard slice_is_sorted(rows[..])`.

Use `slice_find(rows[..], &key)` for the first matching position in
an unsorted window. `Some(i)` counts from the window's start. `None`
means no element matches, including when the window is empty. The
[duplicate-key example](tests/collections/slice_keys.vive) searches
a suffix using a borrowed element as the query.

The [complete example](../examples/compare_windows.vive) compares overlapping
windows of two-field keys. The first pair differs. The last two keys match.

<!-- vive:run -->
```sh
./vive run core/examples/compare_windows.vive demo
```

```json
{"status":"ok","result":1}
```

### Sort rows or indices by one or more keys

Select [`radix_sort`](radix_sort.vive) when each key is an unsigned
integer and each row is safe to copy. Give the sorter an element type,
a count and two disjoint windows. Pass `RowCell` after the keys to move whole rows.
Here station comes first, then time. The last key has highest priority.

<!-- vive:check -->
```vive
import std.radix_sort (RowCell, StableRadixSort)

record Reading repr C station time value:word derive copy forget
signature Batch edit rows scratch:mutview<Reading>
fn timestamp(r:Reading):word => r.time
fn station_id(r:Reading):word => r.station

instantiate StableRadixSort order Batch Reading rows.len rows scratch [timestamp station_id] RowCell

fn sort_batch ..Batch
  order(..)
```

Equal keys retain their original order. Give `scratch` room for as
many rows as `rows`. To sort by moving IDs between two fields of
one table, import `FieldCell` and pass `[table id]` and `[table spare]`
in place of the two windows. Supply `FieldCell` after the keys.
Keep each score at its original ID so the key function can read
`table[id].score`. See the [index sort](tests/collections/radix.vive).
Each key function takes the item last and can take named parameters
from the signature before it.

`order` finds the varying bits itself. If you already accumulated
a mask while filling the input, use `order_with_mask(.., mask)`.
A nonzero mask **must include every varying bit of the first key**
(`timestamp` here). Zero requests discovery. The sorter finds the varying
bits of each remaining key.

For contiguous rows, `StableRadixRows` owns the temporary storage.
Supply the row type. The sorter edits a mutable view of those rows.
Keys run from least to most significant.

```vive
import std.radix_rows (StableRadixRows)
instantiate StableRadixRows sort_readings Reading [timestamp station_id]
```

When each key is an integer field, `StableRadixFields` derives the ascending
order from its integer type, including its signedness. List the fields
from least to most significant. Pass an editable view to the generated sorter.

```vive
import std.radix_rows (StableRadixFields)
instantiate StableRadixFields sort_readings Reading [time station]
```

Empty, short and ordered inputs need no workspace. On larger inputs the first
inversion triggers one allocation of `readings.len` rows before any insertion
writes. A refused allocation leaves the rows intact. The workspace is released
on success or refusal. Later projection failures preserve earlier edits.

Supply key functions that return the same result for a given item
throughout the sort. Empty and single-row inputs can return without
calling any key. If each row must pass a check, validate it before
sorting. If a checked read, write or projection refuses,
earlier edits remain visible. For an owner whose residents cannot be
copied, use [the stable vector sort](stable_sort.vive).

For short sequences, select [`insertion_sort`](insertion_sort.vive).
The radix modules also export these operations. `SortBy` sorts the
first `count` copyable rows in place. To keep them sorted as they arrive, use
`InsertSorted` with a spare cell at `rows[count]`.

```vive
expand SortBy rows count current prior
  if prior.id <= current.id break

expand InsertSorted rows count next prior
  if prior.id <= next.id break
count += 1
```

Break on equal keys to preserve their order. Both fragments accept
an optional final start index. Insertion evaluates the item once
before shifting any rows, so its fields can come from the same
array. Earlier shifts survive if a comparison refuses.

One insertion takes at most `count` shifts. Sorting a long sequence
this way can take quadratic time. [More examples](tests/collections/radix.vive)
use `InsertionSort` to sort a single field without moving its row.
`OpenInsertion` lets you fill the vacated position yourself. Both take a cell
fragment as their last argument. Use `RowCell` for a whole row or `FieldCell`
for one field.

### Borrow temporary rows

`WithScratch` from [`std.scratch`](scratch.vive) lends the body exactly
the requested number of zeroed rows. Use a copyable row type that admits
`..0`. In this example the local array fits five axes. A larger shape
uses a temporary vector.

```vive
expand WithScratch axes Axis 5 shape.len
  lay_out(edit axes, shape strides)
```

The local capacity must be a positive literal. The length expression runs
once. A window that fits the array, including an empty one, needs no
allocation. Allocation refusal skips the body. Either exit releases the
workspace and preserves writes already made to caller-owned data.

Both storage choices share one copy of the body. An
[inline entry](../design/packages.md#forward-a-store-from-an-inline-entry)
can still call the library to create and release an empty vector. If
that cost matters, compare a direct call with the local array and a
separate helper for longer inputs.

### Reduce a view to one value

Select [`fold`](fold.vive) to fold one typed view. Select
[`view_fold`](view_fold.vive) if you also need row or column operations.
Give `ViewFold` a name, an item type, a state type and an operation.
For example, the following function finds the highest reading or keeps
the previous peak if none is higher.

<!-- vive:check -->
```vive
import std.fold (ViewFold)

instantiate ViewFold highest i16 i16 max

pub fn update(values:view<i16>, peak:i16):i16
  return highest(values, peak)
```

The generated private function starts with the supplied state.
It visits each item in order, updating the state with `combine(state, item)`.
An empty view returns the starting state. The first refusal stops the fold.
You can pass a checked function of your own and use a different type
for the state, as in [this record example](../tests/integration/packages/record-client.vive).
The compiler knows the operation at each call site.

You can supply a block size as the last argument to `ViewFold`.
Use this when adjacent values form natural groups of a fixed size.

```vive
instantiate ViewFold peak word word max 8
```

`peak(values, seed)` visits full blocks of eight, then the remaining
items. It passes the result of each block to the next without changing
the order of operations. The compiler sees the same item count on
every full block. Omitting the size or setting it to zero leaves one
loop over the whole view.

### Reduce several rows together

For streams that share an index, put a static list of accumulator and
source pairs inside the loop. This example finds the highest byte of
each stream. With no bytes, each peak stays zero.

<!-- vive:check -->
```vive
pub fn peaks(a b:bytes, n:word) -> left right:word
  x:word := 0
  y:word := 0
  for pos in ..n
    static for (peak, stream) in [(x,a), (y,b)]
      peak = max(peak, stream[pos])
  return x y
```

At each position the first pair updates `x`, then the second updates
`y`. For ordered floating-point sums, start with the first sample.
A single negative zero then keeps its sign.

<!-- vive:check -->
```vive
pub fn sums(a b:bytes, n:word) -> left right:f32
  guard n != 0
  x := a.f32le[0]
  y := b.f32le[0]
  for i in 1..n
    static for (total, stream) in [(x,a), (y,b)]
      total += stream.f32le[i]
  return x y
```

Here `i` counts four-byte little-endian samples. Empty or short
inputs refuse. See the [packed cell examples](../tests/integration/typed_lanes/maps.vive).

### Fold columns of a byte matrix

Use `ColumnSums` from `view_fold` for one ordered floating-point
sum per column. Pass the cell width in bits (`32` or `64`), both
views, the column and row counts, the first byte offset and the
distance in bytes between rows. Negative distances use a two's
complement word. This example publishes each NaN in canonical form.

<!-- vive:check -->
```vive
import std.view_fold (ColumnSums)
import std.ieee_bits (f32_bits_canonical)

pub fn sum_columns(src:bytes, edit dst:mutbytes, start pitch rows:word)
  let row:bytes
  length := (dst.len / 4) * 4
  bytes.window row src start length pitch rows 0 ?
  columns := row.len / 4
  expand ColumnSums 32 dst src columns rows start pitch
  for i, bits in dst.u32le over ..columns
    dst.u32le[i] = f32_bits_canonical(bits)
```

The window checks all rows before the first write. Each sum starts
with its first sample and adds later samples in row order. Omit
the last loop to publish the original result bits. If the caller
allows an empty matrix, decide what to return before asking for
row zero. Both `ColumnSums` and `FoldColumns` start with that row.

For another operation, import `FoldColumns` and replace the sum and last loop with a
`FoldColumns` body. It copies the seed row, then binds each later row's byte
offset and each column's index. For example, take a column maximum
over unsigned words.

```vive
  expand FoldColumns 32 dst src columns rows start pitch base i
    value := src.u32le[@base + 4 * i]
    if value > dst.u32le[i] then dst.u32le[i] = value
```

### Sum adjacent pairs

Import [`pairwise_sum`](pairwise_sum.vive) for these two reductions.
Use [`view_fold`](view_fold.vive) if you also need ordered folds.

`PairwiseSum bits data leaves` adds adjacent little-endian floating-point
cells in place. Each level writes its sums to the front of `data`. The
next level starts with those sums. Pass `32` or `64` for `bits` and read
the result in the first cell. Each pair evaluates the left value plus
the right value, including when either operand is NaN.

An unpaired final cell advances to the next level with its original
bits. Zero or one leaf takes zero levels. To sum a tile padded with
+0, count those cells in `leaves`.

`PairwiseColumnSums` applies the same tree to each column of a tile.
Pass the number of leaves, the number of columns and the distance
between row starts in cells. Each row should fit in the view and its
pitch should cover all the columns. A short view refuses at the first
missing cell and keeps earlier sums.

<!-- vive:check -->
```vive
import std.pairwise_sum (PairwiseColumnSums)

pub fn sum_tile(edit tile:mutbytes)
  expand PairwiseColumnSums 32 tile 4 2 3
```

The row starts are 12 bytes apart. For input rows `(1, 2)`, `(3, 4)`,
`(5, 6)` and `(0, 0)`, `sum_tile` writes `(9, 12)` in the first row.
The third cell provides spacing between rows.

Both fragments accept a final static `padded` flag, false by default. Pass `true` when
the caller supplies a power-of-two leaf count. This specializes the
pair loop to a complete tree.

### Find the first index that fails a test

Select `partition_point` when you can test an index without building
a sorted collection. For a table sorted by end offset, this example
finds the first range that ends after `offset`.

<!-- vive:check -->
```vive
import std.partition_point (PartitionPoint)

pub fn containing(ends:view<word>, offset:word) -> row:word
  let before i:word
  expand PartitionPoint i ends.len before
    before = ends[i] <= offset
  return i
```

The test must be true for a prefix of the range and false for the rest.
Assign `before` on every path that continues the search. If every
answer is true, the result is `ends.len`. The body can borrow a row,
call another procedure or return early. A refusal inside the body
follows the caller's ordinary failure path.

For sorted records, `expand LowerBoundBy pos rows field key` finds the first
row whose field is at least `key`. `UpperBoundBy` finds the first greater
field. Both accept a final count for an active prefix and return its length
when every row precedes the bound.

Use `expand PartitionRange i first limit before` for a half-open interval.
Both searches require an indented block.
The [implementation](partition_point.vive) reads the bounds once.
An empty or reversed interval returns `first` without testing any index.
Give each search in the same scope its own probe name.

### Mix a SplitMix64 state word

Select the `splitmix64` module and use `bits = splitmix64_mix(state)` to
apply the 64-bit permutation. For a fixed-increment stream, advance the
state with `state +%= Golden::Step` before each call. The same constant
(`0x9e3779b97f4a7c15`) serves as the multiplier for Fibonacci hashing.
Starting at zero, the first advanced state produces `0xe220a8397b1dcdaf`.

To mix a word in place, import `SplitMix64` and write
`expand SplitMix64 state state scratch`. The fragment reads its first place
before writing the result and needs a distinct word of scratch space.
Structural keys and the word hash map share the permutation and supply their
own input words. [Vive implementation](splitmix64.vive), [reference stream](https://prng.di.unimi.it/splitmix.c).

### Find a key or vacancy with Fibonacci hashing

Select the `splitmix64` module. `FindBucket` multiplies the key by
`Golden::Step` modulo 2⁶⁴ and uses the top `b` bits to index a
table of `2^b` slots. It visits consecutive slots, wrapping through
zero, until it finds this key or a slot whose occupancy is zero.

<!-- vive:check -->
```vive
import std.splitmix64 (FindBucket)

places: word
arithmetic wrapping

pub fn insert edit keys:mutview<word> key
  let slot:word
  expand FindBucket slot key keys.len keys[slot]
  keys[slot] = key
```

Here zero marks a vacancy, so callers supply nonzero keys. A separate
stored key supports the entire key space. For example,
`expand FindBucket i key rows.len row.live row.key [row] rows[i]`
binds `row` from `rows[i]` once per visited slot. Occupancy and key
expressions can be evaluated again at each slot. The stored key defaults
to the occupancy expression and is tested only for an occupied slot.

The capacity must be a positive power of two. A full table can return
a matching key. An absent key refuses before revisiting the first slot.
A short view refuses when the search reaches a missing element.

When the caller guarantees a vacancy in a table of at least two slots,
`expand FindBucketWithRoom slot key shift mask keys[slot]` can use
precomputed `shift = 64 - b` and `mask = capacity - 1`. It uses the
same occupancy, key and binding arguments and omits the full-cycle test.

### Generate a Philox4x32-10 block

Select `philox_block` for a stateless permutation. Call
`a, b, c, d = philox4x32_10(counter_low, counter_high, key)` with
four word destinations, each holding one 32-bit lane. The first two
arguments pack the four counter lanes in low-to-high order. The third
packs the two 32-bit key
lanes in the same order. All inputs are words. With both counter words
and the key zero, the output lanes are `0x6627e8d5`, `0xe169c58d`,
`0xbc57ac4c` and `0x9b00dbd8`. The caller chooses the next counter
and how many lanes to consume.

The `philox` module also supplies the permutation and fills buffers
from consecutive counters. `philox4x32_10_blocks(dst, low, high, key)`
fills a byte view with four little-endian 32-bit words per block. The length
must be divisible by 16. Each block advances the 128-bit counter by one,
carrying from `low` to `high` and wrapping after the all-ones counter.

`philox4x32_10_words(dst, low, high, key, lane)` begins at lane
0–3 in the first block and fills complete 32-bit words. The length must
be divisible by four. Both methods validate the shape before writing
and leave the input counter and key available to the caller. The dense
interior uses the same permutation as `philox4x32_10`. [Vive implementation](philox.vive),
[Random123 known answers](https://github.com/DEShawResearch/random123/blob/v1.14.0/tests/kat_vectors#L26).

## Compress a SHA block

Pass a big-endian chaining state and a separate message block as writable
byte views. Each call borrows both views, adds the compression result to
the state and leaves the final sixteen schedule words in the block.

| Module | Call | State bytes | Block bytes |
| --- | --- | ---: | ---: |
| [`std.sha1_rounds`](sha1_rounds.vive) | `sha1_compress_words(state, block)` | 20 | 64 |
| [`std.sha256_rounds`](sha256_rounds.vive) | `sha256_compress_words(state, block)` | 32 | 64 |
| [`std.sha512_rounds`](sha512_rounds.vive) | `sha512_compress_words(state, block)` | 64 | 128 |

If the state or block is too short, compression refuses before changing
either view. SHA-1 advances the sixteen-word schedule two rounds at a
time. On success the block holds W64 through W79 in big-endian order.
Run `./vive coverage core/std/sha1_rounds.vive sha1_compress_words`
to inspect the public compressor’s `referenceFrame` proof. The report
omits `nativeWordDecisions` when no comparison becomes a fixed branch.

For the portable SHA-512 worker’s agreement with
the selected Reference graph, read `renderedViews` in the output of
`./vive coverage core/std/sha512_rounds.vive sha512_compress_words`.

Initialize the chaining words before the first block and pad the message
before its last compression. For incremental input, [`ShaStream`](sha_stream.vive)
keeps a byte count and pending block in the caller's context. The
[SHA-256 example](../tests/integration/portable_sha/contexts.vive) places
them at offsets 32 and 40. Call `sha256_update(context, input)` for
each chunk, then `sha256_pad(context)` and `sha256_compress(context)`.
In this example the context needs 104 bytes. An update refuses before
changing it if the context is too short or the total byte count reaches
2⁶¹. This keeps the message length in bits within a 64-bit word.

## Coverage and gaps

The [collection guide](COVERAGE.md) describes current operations, ownership on both exits, and the checks for each family. The [Rust 1.88 method tables](coverage/README.md) compare individual APIs at recorded revisions. Use the family checks for a behavioral question and the corresponding benchmark report for timing conditions. The [Core specification](../spec/SPEC.md) defines the scope of the checker and its formal model.

When an operation changes, update its guide and the client that demonstrates it in the same change. If you publish measurements, link the report with its revision. [Documentation standard](../../docs/documentation.md)
