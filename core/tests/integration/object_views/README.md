# Typed views of existing storage

Use `ref<T>` for one initialized object and `slice<T>` for a sequence of them. Use `view<T>` or `mutview<T>` when the caller owns bytes and you want to access them with [T’s native layout](../objects/README.md#native-objects). Opening a view borrows the region in place. The following helper returns a mutable view whose lifetime is tied to `data`. [Source](access.vive)

```vive
pub type Writable<T> = mutview<T>

pub fn project<T>(data:mutbytes, first count:word) -> rows:Writable<T>@data
  view.open rows data first count ?
```

Use `rows := project<Sample>(data, offset, count)` to bind the returned
view. Its type comes from the specialized signature. The successful call
ties `rows` to the actual input, including through a type alias.
If the region is invalid, `view.open` takes its `?` failure edge.
The call to `project` passes that refusal to the caller’s active handler.

For a byte parent, `first` is a **byte offset** and `count` is an **element count**. The region must fit. If it is nonempty, the address `base + first` must satisfy the alignment of `T`. The mutable view requires exclusive access. While it is live, the parent cannot read or write the borrowed bytes.

Use `rows[i] = item` to write a named value of the element type. The
store reads its representation and leaves `item` live. For example, the
[`order_rows` fixture](access.vive) sorts records that permit `forget`
without requiring `copy`.

To sort a mutable view in place, write `import std.view_sort (view_sort_unstable)` and call
`view_sort_unstable(rows)`. Equal values may change places. The
sorter keeps the incoming key across comparisons and completes each
exchange before reading another record. If a field is invalid, the call
refuses and completed exchanges remain visible.

On already ordered input, the sorter can stop after a scan. For nearly
ordered input, it attempts a linear number of repairs before partitioning.
When [every field accepts all bit patterns](../objects/README.md#measure-storage-without-creating-it),
the allowance grows by one per record inspected. Restricted layouts keep
their smaller allowance because the point of refusal is observable.

Use [`byte_view<T>` or `byte_view_mut<T>`](../../../std/byte_views.vive)
to borrow an entire region of complete native objects. For example,
[`snapshot`](access.vive) calls `set_sample(byte_view_mut(data), i)`.
The first parameter of `set_sample` is a `mutview<FrameRow>`, so the
inner call can infer `FrameRow`. A partial last row refuses. When
specializing a generic view changes its `stride` literal, the
[source reader](../../../Vive/Compiler/Correspondence/Selection.lean)
checks the original query, the destination and both element layouts.

For two windows of the same unrestricted integer type, use `==` or
`!=` to compare their lengths and contents. In [same_samples](access.vive),
both windows borrow `i16` samples from the same caller-owned bytes. They may
overlap. Comparing two empty windows returns true. The generic helper
requires both `integer(T)` and `bytePlain(T)` at every call.

```vive
import std.byte_views (byte_view)

fn same_window<T>(a b:view<T>) -> same:word => a == b

pub fn same_samples(data:mutbytes, count first size:word) -> same:word
  rows := byte_view<i16>(data)
  left := rows[..count]
  right := rows[first, size]
  return same_window(left, right)
```

With a `view<T>` or `mutview<T>` parent, `view.open` takes both `first`
and `count` in **elements of T**. A fresh Surface local inherits the
parent’s type and access. Declare a `view<T>` child explicitly to borrow
read-only from a mutable parent. An empty child can start at the end.
Use `slice.open` for a `slice<T>` parent. Its child also inherits the parent’s type.

For a `bytes` or `mutbytes` parent, `first` and `count` are byte counts.
The C reader checks both bounds and requires a nonempty child’s pointer
to advance by exactly `first` bytes. An empty child keeps its parent’s pointer.

[`copy_frames`](access.vive) checks both ranges before the first write.
An invalid range leaves the destination unchanged.

```vive
input := source[first,count]
output := edit rows[dest,count]
for i in 0..count
  output[i] = input[i]
```

Run `vive coverage access.vive copy_pairs` to see which parts of the
generated C are verified. When the worker has two build configurations,
`renderedObjects` checks the reached object statements in both. See
`renderedWorker` and `renderedExport` for control flow and public entry.

Try the same command with `mark_run_end` to check a fill whose seed is
the exclusive end of the run. The reader checks both loops against the
same integer. For `fill_pairs` it checks each member and its offset. A
short destination can retain earlier writes on refusal. `pad_and_terminate`
writes spaces, then a zero byte if it fits. Its handler returns the
reached cursor even when space runs out.

For `has_marker`, `renderedWorker` checks each embedded byte, including
the zero byte, and the worker's comparison and refusal on short input.
It covers a single worker without calls or alignment tests. Public entry
and result publication still need a separate `renderedExport` proof.

In an indented logical call, `shade(edit packet.tags[0,n])` lends the
first `n` bytes of an inline byte array. A shared input takes the same
form without `edit`, as in `scan(data[at,count])`. Both coordinates
are evaluated in order. All windows must fit before the callee starts.
See [mark_packet and adjacent](access.vive).

A read-only helper can accept the whole view. For example, `touch` passes
its `mutview<Entry>` to `row_stamp(rows:view<Entry>, index:word)` in
[access.vive](access.vive). The call lends the existing bytes and element
count without copying records. After either ordinary exit, the caller keeps
the mutable descriptor. A returned loan still restricts access until it ends.

For a slice formed from storage, the statement reader checks the lender,
any reference typedef and the complete range expression. Its input
descriptor must cover the fixed array, initialized buffer or unread
cursor suffix. A newly formed empty slice has a null address.
Try `vive coverage surface/spec/examples/observations.vive suffix`.
The refusal result lends the four elements at the start of the caller’s
array. The indexed cut on success still checks its bounds.

The same view can supply several read-only parameters of a logical call.
In `advance_row`, the last argument updates the cursor before `matching_row`
borrows `rows` twice. Both readers use the same descriptor.
The returned row still borrows `rows`, so `advance_row` drops it before
writing to the parent.

In [`copy_entry`](access.vive), `first_to(rows[..cut], edit rows[cut..])`
reads one window and edits the other. The cut counts whole `Entry` records.
It proves the windows are disjoint, so [`shift_both`](access.vive) can
also lend them to two workers that both edit. An out-of-range cut refuses
before either worker starts. Once launched, a sibling can finish its
write even if the other worker refuses.

When a call borrows storage as a read-only view, the native worker
can pass its address and length in a temporary descriptor. This lets
the native compiler reuse stack space between calls. A named window
keeps its existing descriptor. Neither form copies the elements.

An inline array can also supply a view for the duration of a call. In
[`mark_packet`](access.vive), two fields of the same record supply a
`mutview<u32>` and `mutbytes`. With index 2, the word write succeeds,
the byte write refuses, and the caller sees the changed word. The caller
can also lend a byte window such as `packet.tags[0,n]`.

An array or buffer can lend disjoint ranges in one call.
[`split_pairs`](access.vive) writes to a row returned by `singleton`.
After that loan ends, `first_to` reads the prefix of the same
`buffer<Pair>` and edits its suffix. With a cut at 2 the callee refuses after an
edit, and the caller observes that edit. A byte or typed view
returned to the caller keeps the backing borrowed through its last
use. In `read_pair`, a generic call returns a shared row from a
range of a slice.

The native worker borrows the storage of the two editable fields. The
Reference interpreter models the same call using temporary byte regions.
It restores the edited arrays when each loan ends. Run `vive coverage
access.vive packet_edit` to see the checked capabilities. The full
rendered C worker for this example is outside the current proof profile.

In [`edit_pairs`](access.vive), `mark_pair(edit tables[1], i)` lends
a two-element array to a `mutview<Pair>` worker. The write to
`pairs[i].right` survives a later refusal. `item_at(tables[1][0], 0)`
infers the element type from a copy of the selected `Pair` and lends
that copy to the reader. An explicit `item_at<Pair>(tables[1][0], 0)`
lends the resident record directly. `sourceFramed` checks these different
paths. To keep the array as one object, ask for a
`view<array<Pair,2>>` instead. Its length is one. Use
`view.project pairs image 0 ?` to borrow the two elements again.

A path can select record fields and fixed-array elements within a typed
view. For example, `rows[i].entries[j].stamp = next` evaluates both indices
once from left to right, then evaluates `next`. It checks the current row
and writes only the selected field. Out-of-range indices or malformed
siblings prevent that write. Earlier effects of the operands remain.

On a read, each enclosing element is read before the next index. If an
inner index calls a procedure that can change the row, the expression
selects from the earlier copy. Otherwise, the compiler can borrow the
selected field directly, including when a helper advances a separate
scalar cursor. Both forms check the complete row.

For an array or owned collection in the frame, the cursor may also
be a scalar field of the same record or of another record. For example,
`r.rows[r.cursor.at][next(edit r.cursor.at)]` selects the outer row
before `next` runs. The row can own a cell that cannot be copied.
A numeric conversion, `sqrt` or `fma` in the index preserves the loan
when its operands edit only the cursor.
The [field check](../../../Vive/Surface/Frame/InputEdits.lean) requires
an earlier copy if the edit can replace the whole record, reach the
selected storage through another view, or name an unresolved place.

For a fixed `u8` array, [`read_field`](../../../../proofs/lean/checks/ViewC.lean)
reads `rows[0].data.u16be[@change(rows,i)]`. Even if `change` edits the
original, the read decodes two bytes from the earlier copy or refuses
if the pair does not fit. The [worker proof](../../../Vive/Core/Native/ObjectC/Arrays/Octets.lean)
covers every packed integer layout when the C worker checks the dynamic
byte offset and reads the full field. A precomputed or omitted bounds
test or a narrower load from the copy is outside this rule. Check
`renderedWorker` and `renderedExport` for the whole entry.

In [`nested_edit`](access.vive), `rewrite(rows, inner)` keeps the
view descriptor but writes through its `mutview<Batch>`. The guard
reads the earlier stamp, 42. A subsequent read sees 17.

In Core, `view.project entries rows i entries ?` borrows the inline
array of a single `Batch` as a view of `Entry` elements. To borrow just
the timestamp, use `view.project stamp entries j stamp ?` with a
destination of type `view<word>` or `mutview<word>`. A single field
occupies element zero. A mutable projection requires a mutable parent.
Opening the projection checks the index and any restricted values in the
parent. It requires no copy permission on the parent.

A procedure can return the projected field. In [`copy_history`](access.vive),
`history_of` returns `rows[i].row.history` as `mutview<i16>@rows`. Then
`first_cell` returns a shared `view<i16>` of one cell. Finish reading
that cell before editing the history again.

In [`cut_width`](access.vive), two windows cover the same bytes.
On a stored 255, `typed[start,count][i]` reads a `u8` and adding
one with `+%` gives 0. The raw byte read yields a `word`, so the
same addition gives 256. If the range fails, the index never runs.
In [`cut_update`](access.vive), `+%=` stores 0 over the typed 255.
The range opens once. An invalid index prevents the old value read,
so the right side never runs. [`cut_store`](access.vive) writes
a typed cell before updating a big-endian field. A short field window
leaves the earlier cell write visible. Its C worker omits the word
overflow check after reading the 16-bit field. The [worker proof](../../../../proofs/lean/ViveProofs/Renderer/Objects/Step.lean)
recovers that branch’s destination. The stored value still has to fit
in 16 bits.

[`advance_stamp`](access.vive) adds a word to the stamp of one
entry. Overflow refuses and leaves the stamp unchanged. The
[member proof](../../../../proofs/lean/ViveProofs/Renderer/Objects/Member.lean)
checks the addition, comparison and store while the stamp remains
inside the C record.

[`lookup_pair`](access.vive) builds a table of two fixed pairs.
The row and column select one of four words. A missing row returns
zero. Its [C reader](../../../Vive/C/Objects/Locals/Parser.lean)
checks the element indices in every initializer.

In [`window_method`](access.vive), `packets[1..][row].u16(delta)[0]`
calls the edited packet’s method and reads its first result element.
`packets[1..][row].tags.u16(order)[0]` reads an ordered pair of bytes.
The receiver type selects the meaning in both cases. The
[worker proof](../../../../proofs/lean/ViveProofs/Renderer/Objects/Member.lean)
covers the checked increment of the 16-bit packet ID. The top two
bits of the new ID select a tag for the first element of the returned
copy. Overflow leaves the packet unchanged. An invalid tag index or a
later failed packed write leaves the increment visible.

In [`window_fields`](access.vive), `packets[lo..hi][row].tags[..1]`
lends a byte from row `lo + row`. The next call edits a suffix
of that row’s `data` array. Its `edit` applies to the row window and
the selected field. The two loans end independently.

In [`field_suffix`](access.vive), a conditional selects one array as
a shared `view<u32>`. After its last read, `edit packets[row].data[1..]`
lends a writable suffix. Index zero in the helper is index one in the
original field. The same cut on `tags` lends `mutbytes`.

In [`field_choice`](access.vive), each arm cuts a field. Only the
selected row and bounds are checked. The writable result keeps
`packets` live across the join, so the temporary projection can
end there. After the last write, the next choice can edit the tags.

In [`history_read`](access.vive), each subscript advances a counter.
If the outer row is invalid, the inner subscript and later call argument
never run. The framed reader checks these projections in order and
tracks the completed window through the call.

A [direct read](proofs.py) such as `rows[i].values[next(edit n, j)]`
keeps the projected field live while `next` runs. To prove that its
backing bytes survive, the framed reader follows the ordinary calls
from `next`, including recursion. Each body can edit scalar slots.
A foreign call, byte write or object loan that needs a restore falls
outside this proof.

In [`field_windows`](access.vive), `edit packets[row].data[..]` loans
the array in place. In `field_snapshot`, the bare `edit packets[row].data`
uses a copy of the row. Both retain changes on refusal. Only the window
retains changes on a fault.

In [`edit_fields` and `fork_fields`](access.vive), one call or worker
pair edits a packet’s data and tags through the same typed view.
The fields occupy disjoint bytes even when both indices select the
same row. Each argument checks its own row, including the `ready`
flag. If the second selection refuses, the callee never starts and
the first field is unchanged. `relay_fields` skips whole bundles,
selects an inline pair and evaluates two indices that update a counter.
A helper narrows the data field before launching the workers.
`dispatchEntry` follows both projections, and `workerSeparation`
shows that neither worker can write into its sibling’s field.

In `fork_edges`, a generic helper returns three mutable windows.
The caller reads the middle length, then lends the last and first windows
to two workers. A short last window can refuse while the worker on the
first window still writes. The middle element stays unchanged.

`fork_middle` cuts a view at a caller-supplied pivot, then splits
both halves. It lends the suffix of the first half and the prefix
of the second. An invalid cut refuses before dispatch. On success,
the workers address their own windows in the original storage.

To lend the bytes of a range of rows, give `view.open` a byte destination.
Both coordinates count **elements**. The resulting length counts **bytes**.
For example, with `rows:mutview<u32>`, this lends bytes 8 through 19.

```vive
let part:bytes
view.open part rows 2 3 ?
```

Use `view_bytes(rows)` or `view_bytes_mut(rows)` from
[`byte_views.vive`](../../../std/byte_views.vive) for the full range.
The mutable form needs a mutable parent. The entire element must admit
every bit pattern and have no padding. Opening checks the range and the
size in bytes without visiting each row. Zero elements can start at the
end. [`byte_windows`](access.vive) shows all three forms.

With a `bytes` or `mutbytes` destination, `view.project` exposes the
selected field's complete object representation in native byte order.
Omit the field path to select a whole element. Both forms require an
initialized typed view. Every selected scalar must admit all bit patterns,
and the selected object must have no padding, including within arrays and
nested records. Booleans and integers with restricted ranges are excluded.
Restricted siblings elsewhere in the parent are still validated.

```vive
let both:mutbytes
view.project both rows i history ?
invoke copy_pair both[0,2] both[2,2] ?
```

Here `rows` is a `mutview<Sample>` and `history` is its two-element
`i16` array. The two disjoint windows let [the byte kernel](access.vive)
copy one element over the other. The parent stays borrowed until the
last use of the child. `vive coverage access.vive mirror` reports the
checked source route, physical offset and byte extent.

For several edits to one row, `edit.call(update_sample, rows, i, visits, mode)`
passes a validated snapshot to the callback. Success and refusal both
write its updated fields back, preserving padding. A fault skips writeback.
Prefer a field assignment when only one part of a large row changes.

Inline arrays support the same field syntax. For example,
`batch.entries[i].row.on = batch.entries[j].row.on` copies the selected
element, updates it and exchanges it with the resident. Core checks the
element's copy and forget permissions. To update several fields together,
read one element into a local, edit it and assign it back.
`batch.entries[i] = item` leaves a copyable `item` available.
`batch.entries[i] = move item` transfers it.

## Borrow two writable regions

Split a byte or typed view directly with `return data[..cut], data[cut..]`.
The result types choose which side is writable. For new locals, mark each
writable side with `edit`. [`mirror_cut`](access.vive) copies the last
32-bit value before the cut into the first cell after it.

```vive
left right := rows[..cut], edit rows[cut..]
```

The cut counts elements in `rows`. Either side can be empty. If `cut`
exceeds `rows.len`, neither loan escapes.

[`fork_sides`](access.vive) borrows the first half of a generic split
as `front := edit lo[..]`. A helper starts two workers on the same
packet field in `front` and `hi`. `workerSeparation` follows both the
whole loan and the fields back to the two disjoint ranges. An empty
side or invalid packet refuses the selection before either worker starts.

Write [`import std.byte_views (byte_views_mut)`](../../../std/byte_views.vive) to borrow two
parts of one allocation in a single call. [`mark_regions`](access.vive)
uses a table of 32-bit tags followed by a table of 64-bit values.

```vive
tags, values := byte_views_mut<u32,word>(data, n, offset, m)
```

`n` and `m` count elements. `offset` is the byte where the second
table starts. For example, with `n = 3`, `offset = 16` and `m = 2`,
the two tables occupy bytes 0–11 and 16–31. The four intervening
bytes stay untouched.

Each table must fit on its side of the split. Each nonempty table
must start at an address aligned for its element type. If either check
fails, neither loan escapes and the bytes are unchanged. On success
both tables refer to the original storage. End both loans before
using `data` again.

The views can also go to separate workers. In [`fork_regions`](access.vive),
`data_tags` returns three `u32` elements and two `u8` tags from a single
allocation. At byte offset 13 the workers edit bytes 4–7 and byte 14.
At offset 11 the first table would cross the cut, so neither worker
starts. `workerSeparation` follows each table through the helper at
its own element width.

For a header of variable length, first split the bytes. Either half
can then be split again or borrowed with a different layout.
[`mark_payload`](access.vive) keeps the header writable while it
edits two fields of the body.

```vive
header, body := byte_split_mut(data, size)
tags, values := byte_views_mut<u32,word>(body[0,16], 1, 8, 1)
```

The split accepts offsets from zero through `data.len`, inclusive.
The second call uses offsets relative to the body.

Run `vive coverage access.vive mark_regions` from this directory.
The `sourceFramed` check follows the fresh names in the call back to
the two declared results. Native stores have separate coverage.

## Inspect one replacement

From the repository root, run `./dev build vive` with the [Core toolchain](../../../README.md#try-it). Then inspect the bytes after `replace` writes a `Sample`.

<!-- vive:run -->
```sh
core/.lake/build/bin/vive opt inspect core/tests/integration/object_views/access.vive replace \
  --emit reference -- hex:00ab01000200feff 0 1 -3
```

```json
{"status":"ok","result":-2,"mutableBytes":[[1,171,253,255,253,255,253,255]]}
```

At offset zero, the view covers one eight-byte row. `replace` reads the previous row, fills the three integer fields with −3 and sets its boolean. The JSON result is `-2`, the previous row’s last history value. `mutableBytes` contains the updated region, shown below in hexadecimal.

| Field | Before | After |
| --- | --- | --- |
| `on` | `00` | `01` |
| Padding | `ab` | `ab` |
| `measurement` | `01 00` | `fd ff` |
| `history` | `02 00 fe ff` | `fd ff fd ff` |

## Read and write a view

| Instruction | What it checks or changes |
| --- | --- |
| `view.len` | Reports the element count. |
| `view.read dst region index ?` | Checks the index and every restricted integer and boolean in the selected object before publishing a value. |
| `view.write region index src ?` | Checks the index, copies the initialized member bytes and preserves padding. The source remains live. |
| `array.fill dst value` | Initializes each element of an array with a copy of `value`. |

C callers pass a typed pointer and element count. Rust value-root bindings
take a slice or mutable slice. The entry checks the storage extent including
padding. The caller supplies live storage and respects mutability.

An indexed record read gives the caller a snapshot. Later writes leave that
copy unchanged. For an unrestricted record, the native compiler can load
fields directly into a private local, copying each inline array as a block.
Restricted values must pass validation before the destination is written.
Stores preserve padding. [The load proof](../../../Vive/Core/Native/ObjectC/Scripts.lean)
shows that these copies recover the same value. For a one-element array,
the C reader accepts a direct check or transfer at `data[0]` when the
declaration confirms the extent. The [object script proof](../../../Vive/C/Objects/Template.lean)
shows that this visits the same bytes in the same order.

Native views use native byte order. Reference models aligned regions and
little-endian storage. Use packed-byte layout operations for unaligned fields
or a wire format with a specified byte order.

A packed scalar view names its layout in the type. Its length, indices and
window bounds count complete fields. Its `.stride` gives the number of
bytes per field. The converter changes the byte order of each complete
24-bit sample. The tail starts at byte `samples.len * samples.stride`.

```vive
type Samples = bytes<u24be>

pub fn transcode(edit dst:mutbytes<u24le>, samples:Samples)
  for i, value in samples
    dst[i] = value
  for i in samples.len * samples.stride..samples.bytes.len
    dst.bytes[i] = samples.bytes[i]
```

Use `mutbytes<u24be>` to write a field. The same notation accepts `u8`,
16-, 24-, 32-, 48- and 64-bit unsigned integers and 32- and 64-bit floats.
Use `le` or `be` for multi-byte layouts. Indexed access checks the entire
field even under wrapping arithmetic. A callee can borrow a mutable view
for reading when both layouts match.

The independent `sourceFramed` check follows these indices through
the [converter and scalar reads](access.vive). Try
`vive coverage core/tests/integration/object_views/access.vive readings_total`
from the repository root. The check distinguishes a cell index from
a byte offset and retains the selected byte order. For a
[nested selector](../source_forms/logical_calls/packed.py) such as
`data.Packet.words.stride`, it checks the width of `words`. If the
access opens a loan, that loan must come from `data`. In a chain of
layouts, the last selector sets the width and byte order. Each cut
uses the preceding layout's units. In `view(src, edit calls).u16le.BE[1..][@1]`,
the call runs once. With `type BE = bytes<u16be>`, the cut skips one
two-byte cell and `[@1]` skips one more byte. The read starts at byte 3
of the returned view, most significant byte first.
The [packed access tests](../source_forms/logical_calls/packed.py)
check the source reconstruction and rendered accesses for long chains
on cuts and returned views.

From raw bytes, bind `samples := data.u24be` or pass `data.u24be` to a
typed parameter. Use `samples.bytes` for the full backing extent, including
any incomplete trailing field. Both `data.u24be[i]` and `samples[i]` read
at byte `3*i`. Use `[@i]` on either view to start at byte `i`. Built-in
selectors such as `u24be` and `len` keep their meaning even if a visible
layout alias has the same name. In `data.u24le[1..].bytes[1..].u16be[1..][0]`,
the three cuts skip three bytes, one byte and two bytes, respectively.
The read takes the next two bytes in big-endian order.
C callers pass a byte pointer and byte count.

From the repository root, build and run the [execution checks](execution.py)
with the host C compiler.

```sh
./dev check source --match object_views/execution.py
```

The runner compares the full byte image to Reference on success and refusal,
including malformed fields and the padding sentinel. It tests address alignment
separately by starting one byte into aligned storage and opening a view seven
bytes later.

Use `--match object_views/admission.py` to check [borrow and layout errors](admission.py),
including reads of a parent with a live mutable child. Use `--match object_views/proofs.py`
to check [proof coverage](proofs.py) of indexed accesses and [disjoint windows](packed.vive).
Only the proof client needs `viveCoverage`. Use `--match object_views` for the
[complete suite](check.py).
