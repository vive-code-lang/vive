# Numeric, byte and text primitives

| Task | Start here |
| --- | --- |
| Read or edit named fields at known byte offsets | [Packed layouts](../../surface/SYNTAX.md#read-or-edit-packed-fields-in-place) |
| Apply one algorithm to several integer widths | [Little-endian cells](#generate-operations-on-little-endian-integers) |
| Read fields from either end of a packet or retry a parse | [Packet cursors](#parse-a-packet) |
| Copy part of a byte view or move an overlapping range | [Byte windows](#copy-a-byte-window) |
| Check a stream in chunks | [CRC32](#continue-a-checksum) |
| Read a bottom-up image, inspect padding or copy rows | [Byte planes](#work-with-strided-rows) |
| Find a byte, compare keys or decode a field | [Byte and text operations](#search-and-decode-bytes) |
| Check a shift, round a size or reduce a fraction | [Word arithmetic](#compute-with-words) |
| Find the remainder of two multiword integers | [Unsigned limb remainders](#unsigned-limb-remainders) |
| Sort or classify floating-point encodings | [IEEE comparisons and sorting keys](#compare-floating-point-encodings) |
| Convert stored numbers with a defined rounding rule | [Numeric conversions](#convert-numeric-encodings) |
| Convert strided integer or float rows | [Integer and binary32](#convert-integer-and-binary32-rows) |
| Match a native caller's rounding mode and exception behavior | [Ambient arithmetic](#use-the-host-floating-point-environment) and [formulas](#choose-a-native-formula) |

Ordinary calls and conversions propagate refusal to the active handler.
To recover at the call site, see [how to handle refusal](../../docs/agent-guide.md#choose-the-call-form-by-what-happens-on-refusal).

## Index whole cells

Import [byte_layouts.vive](byte_layouts.vive) for the little-endian
integer layouts `LE16`, `LE24`, `LE32`, `LE48` and `LE64`, and the
floating-point layouts `LEF32` and `LEF64`. Use the `BE` prefix for
big-endian data. In a package, keep each import and select the
[standard modules in the manifest](README.md#add-a-module-to-a-program). If a sibling file declares the
layout, import that file where you use its selectors.

The library declares the byte orders with `static for`.
Each width supplies a type name such as `LE{width}` and the codec
`u{width}le`. Every generated codec must be a supported byte layout.

| Expression | Interpretation |
| --- | --- |
| `data.LEF32[2]` | Read the third binary32 value, starting at byte 8. |
| `data.BE24[2]` or `data.u24be[2]` | Read the third three-byte cell, starting at byte 6. |
| `data.BE24[@2]` or `data.u24be[@2]` | Read three bytes starting at byte 2. |
| `data.BE24[2,5]` | Borrow five complete cells starting at cell 2. |

The same selector works on contiguous octets in a fixed array, a
buffer, a borrowed view or a record field. For example, if
`packet.data` has type `u8[7]`, `packet.data.BE24.len` is 2.
Pass `packet.data.BE24` directly to a procedure that reads `BE24`.
It borrows the original seven bytes, including the trailing byte.
Writing a cell requires exclusive access.

For an array of records, write `rows[i].data.BE24[j] = value`.
This updates one cell of the selected record. A fixed array in a
cell or a sparse slot works the same way. If the record itself
has a field named `BE24`, a projection on that record uses the field.

A loop can use the same name. `for i, x in data.LE32` visits each
complete word with its cell index and skips any trailing bytes.
The [row conversions](bfloat16_rows_api.vive) use this index to write
corresponding cells in a second buffer.

For example, a reader can lend a window of big-endian samples to a
writer that stores them in little-endian order.

<!-- vive:check -->
```vive
import std.byte_layouts (BEF32, LEF32)

pub fn window(src:BEF32, first count:word) -> samples:BEF32@src
  return src[first,count]

pub fn save(src:BEF32, edit dst:mutbytes, first count:word)
  samples := window(src, first, count)
  guard count <= dst.LEF32.len
  for i, reading in samples
    dst.LEF32[i] = reading
```

`@src` ties the returned view to the original storage. Both bounds
checks run before the first write. The loop preserves the bit pattern
of each sample, including signed zero and NaN payloads. If the
destination always has the same layout, declare `edit dst:mutbytes<f32le>`
and use `dst.len` and `dst[i]` directly.

The cell forms check that the entire access fits. When converting an
existing byte offset, check the width and overflow behavior of any
arithmetic that computed it. An explicit wrapping multiplication can
select a valid byte offset even when the cell index is out of bounds.

## Generate operations on little-endian integers

[byte_layouts.vive](byte_layouts.vive) exports `LECells`. Its rows name
the one-, two-, four- and eight-byte integer layouts, their byte widths
and their low-bit masks. Use the rows to generate a family of checked
operations without a runtime width test.

<!-- vive:check -->
```vive
import std.byte_layouts (LECells)

static for cell width mask in LECells
  pub fn write_{width}(edit dst:mutbytes, offset value:word)
    dst.{cell}[@offset] = value & mask
```

For example, `write_2` stores the low 16 bits at a byte offset after
checking that both bytes fit. The [lookup](byte_translate.vive) and
[transpose](transpose_api.vive) algorithms use the same rows. They
bind `cell width _` to skip the mask.

When the size comes from an input, compare it with each width in
`LECells`. The selected branch uses the row's layout and mask.

<!-- vive:check -->
```vive
import std.byte_layouts (LECells)

pub fn store(edit dst:mutbytes, offset size value:word)
  static for cell width mask in LECells
    if size == width
      dst.{cell}[@offset] = value & mask
      return
  fail
```

The procedure refuses a size other than 1, 2, 4 or 8 or a store
past the end of `dst`. To generate only the 1-, 2- and 4-byte
branches, nest the size test under `static if width <= 4`.

## Parse a packet

Select [`byte_words`](byte_words.vive) for padded reads and the
`word_identity` map. [`byte_io`](byte_io.vive) also exports both.

`byte_prefix_word(src index)` reads up to eight
bytes starting at `index`, most significant byte first. It fills any
missing low bytes with zeros. For example, `byte_prefix_word("abcd", 2)`
returns `0x6364000000000000`. It refuses when `index >= src.len`.
Lend a window of `src` to stop the read before the end of the source.
The [export proof](../../proofs/lean/ViveProofs/Exports/BytePrefix.lean)
covers padding, refusal and both public calling conventions.

For a field at a byte offset, use `read_le16(src, offset)` or `write_le16(dst, offset, value)`. The 32-bit procedures take the same arguments. The mutable view permits stores and retains its descriptor. The `*_order` procedures select little endian at zero and big endian otherwise. `bytes_at(src, offset, pattern)` returns 1 for a complete match or 0 for a mismatch or short input. An empty pattern matches through `src.len`, inclusive.

If you keep a bit offset `pos`, use `bits_read(src, edit pos, width)` for most significant bit first or `bits_read_le(src, edit pos, width)` for least significant bit first. Both can read up to 64 bits from an unaligned offset. A zero-width read returns zero even at the end of the view. A refused read leaves `pos` unchanged.

To peek at one to eight MSB-first bits without advancing, use `match try bits_peek_u8(src, pos, width)`. If the field is truncated, `err(prefix)` carries the available bits padded with low zeros. For example, peeking at six bits from offset four of `0b00001011` yields `0b101100` on refusal. [Executable peek cases](../bench/bit-reader/check.py)

For sequential fields, open a cursor over the unread interval `[first, stop)` of a borrowed byte view. The cursor belongs to that exact view. [Byte I/O](byte_io.vive) · [Cursor source](cursor.vive)

| Open | Offset unit | Peek or read result |
| --- | --- | --- |
| `byte_cursor_open` | Bytes | A borrowed window |
| `bit_cursor_open_be` | Bits, most significant first in each byte | A word of up to 64 bits |
| `bit_cursor_open_le` | Bits, least significant first in each byte | A word of up to 64 bits |

`byte_cursor_peek` and `bit_cursor_peek` inspect the next field. `cursor_consume` advances by a checked width. The corresponding `read` combines both steps. All three operations take the width as a shared word. Append `_back` to work from the suffix in the field's original bit or byte order. A refused read preserves both offsets.

For example, the bytes `81 a5 ef 42` contain a 24-bit packet at bit offsets `[3, 27)`. With an MSB-first cursor, a 25-bit read refuses. Reading 11 bits from the front then yields `0x69`, and reading 13 from the back yields `0xf7a`. The offsets meet at 14. [Executable case for both bit orders](../bench/bit-reader/cursor.vive) · [Vorbis setup parser](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/vorbis/parser.vive)

For a speculative parse, `cursor_fork` the interval, read fields on the trial and drop it to roll back. `cursor_commit` consumes the trial and adopts its remaining interval if it fits inside the parent's **current** bounds. If the parent has advanced past the trial's start, the commit refuses and retains both cursors.

### Read a unary prefix across fragments

The MSB-first reader supports unsigned and signed fields and counts zeros through a terminating one. `bits_unary_bounded` advances only after finding the terminator within the bound. For cumulative input, keep the bit offset `pos` and zero count `zeros` between calls to `bits_unary_continue`. Pass the full input received so far each time. [MSB-first reader](bit_reader.vive) · [Fragment and bound checks](../bench/bit-reader/check.py) · [FLAC framing cases](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/flac_framing_check.py)

| Outcome | What the caller does |
| --- | --- |
| Success, `ready = 0` | Keep the updated count and position. Resume when more bytes arrive. |
| Success, `ready = 1` | Use `zeros` as the prefix length. `pos` is past the terminator. |
| Refusal | Handle the invalid prefix or bound. Both inputs retain their values from the start of this call. |

The scanner clips its search by the remaining quota, representable cursor positions and view length, then reads whole words between its partial head and tail. For LSB-first data, `bits_ones_le` counts ones through a terminating zero and preserves the offset on refusal. [LSB-first reader](bit_reader_le.vive) · [Guarded reads](../bench/bit-reader/check_le.py)

## Write bit fields

The [MSB-first writer](bit_writer.vive) advances a bit cursor in a
mutable byte view. `bits_write` takes the low 0 to 64 bits of a word.
`bits_write_unary` writes the requested number of zeros followed by
one. Each operation checks the entire field before changing any byte
or advancing the cursor. It preserves the bits on both sides of the
field. A zero-width field may start just past the final bit.

<!-- vive:check -->
```vive
import std.bit_writer (bits_write, bits_write_unary)

pub fn encode(dst:mutbytes):word
  pos := 1
  bits_write(dst, edit pos, 3, 5)
  bits_write_unary(dst, edit pos, 9)
  return pos
```

Starting with `ff ff`, this writes `d0 07` and returns 14.
To append whole bytes at a bit position, use
[`bits_copy_bytes(src, dst, edit pos)`](bit_copy.vive).

The [little-endian packer](bit_packer.vive) owns pending bits in a
writer. Start at a byte offset with `bits_le_begin(at)`, then use
`bits_le_append(dst, edit writer, width, value)` for fields up to
32 bits. `bits_le_position(writer)` reads the bit position.
`if try invoke bits_le_finish(dst, writer, used)` consumes the writer
on success and returns the end offset after padding with high zeros.
On refusal, retry with enough room or call `bits_le_cancel(move writer)`.
Words written by earlier appends stay in the destination.

## Copy a byte window

Use `byte_copy(src, dst)` to copy all of `src` into the prefix of
a disjoint `dst:mutbytes`. A short destination stays unchanged. Bind
the result to get the byte count, or call it as a statement. Both
views retain their descriptors while `dst` permits writes.

For a subrange, use `byte_copy_range`. Its last three arguments are
the source offset, destination offset and byte count. This example
copies bytes 5 through 12 into the first eight bytes of `dst`.

<!-- vive:check -->
```vive
import std.byte_copy (byte_copy_range)

pub fn copy_header src:bytes dst:mutbytes
  byte_copy_range(src, dst, 5, 0, 8)
```

For a move inside one mutable view, use `byte_move(data, 5, 0, 8)`
from `byte_ranges`. The destination receives the original source bytes
even when the ranges overlap. Both functions check the full ranges before
writing. A zero count permits an offset at the end of either view.
[Copy](byte_copy.vive) · [Move](byte_ranges.vive) · [Guarded tests](../bench/byte-ranges/README.md)

The [copy](../Vive/Core/Reference/Library/ByteCopy/Transfer/Model.lean)
and [window](../Vive/Core/Reference/Library/ByteCopy/Window/Model.lean)
models require backed, separated views with word-sized lengths and a
writable destination. They allow distinct windows of one allocation.
The selected Reference bounds are $16+8n$ for `byte_copy`, $15+8n$
for `byte_copy_range` and $11+8n$ for the identity map `byte_copy_bulk`.
Here $n$ is the number of bytes copied, zero on refusal. These bounds
cover the checked calls and both scalar paths.

## Continue a checksum

Use `import std.crc32 (crc32_ieee_update)`. Pass the previous register to `crc32_ieee_update` for each borrowed buffer. The caller chooses the initial register and final XOR. For a custom loop, `crc32_ieee_step8` applies eight reflected shifts with polynomial `0xedb88320` to a word, including values above 255. For the unreflected IEEE polynomial, `crc32_ieee_msb_entry` computes the contribution of the low eight bits. Ogg and FFV1 combine that contribution with the previous register shifted left by eight. [CRC32](crc32.vive) · [Step functions](crc32_step.vive) · [Split checksums](../bench/bit-reader/check_le.py)

The [native CRC-32 provider](native/crc32.vive) accepts the same
register and arbitrary byte alignment. Pass chunks of any size without
padding. [Select the provider and grant assembly](../design/packages.md#select-a-native-standard-module).

## Work with strided rows

Import [`byte_views`](byte_views.vive) to borrow whole native objects.
`rows = byte_view<Row>(data)` opens immutable rows.
`byte_view_mut<Row>(data)` opens writable rows on mutable bytes.
Both check alignment and refuse a partial final row. An empty input
gives zero rows. The compiler supplies the padded size of `Row` as
`rows.stride`. Reads validate restricted fields as usual.
[Mutable example](../tests/integration/object_views/README.md)

To lend the bytes of a typed view, use `view_bytes(rows)` for a read
or `view_bytes_mut(rows)` for an edit. These helpers borrow the original
storage in native byte order. The element must have no padding and accept
every bit pattern. For example, a view of `u32` can lend its bytes, while
a view of `bool` cannot. Use [`view.open`](../tests/integration/object_views/README.md)
to select a range of elements instead.

For a fixed number of rows that a loop needs at the same time, use
`ByteRows` or `ByteRowsMut` from `byte_views`. This [example](../tests/integration/object_views/access.vive)
copies three packed rows into separate rows of a wider image.

```vive
expand ByteRows packed src 0 width width 3
expand ByteRowsMut row dst 0 width pitch 3
for i in ..width
  static expand j in ..3
    row{j}[i] = packed{j}[i]
```

Give the name prefix, parent bytes, initial offset, row width, pitch
and compile-time row count, in that order. The first
line lends `packed0`, `packed1` and `packed2`. Shared rows accept
signed pitches and may overlap. Mutable rows run forward. With multiple
nonempty rows, the pitch must be at least the width. Each view has
exactly `width` bytes. A zero width yields empty views at the parent
origin. An invalid layout takes the current failure route before the loop
writes. Set `on fail goto fallback` inside a block to try another layout.

`byte_plane(data, origin, pitch, width, rows)` borrows a descriptor. Row `y` starts at byte `origin + y * pitch` and spans `width` bytes. The pitch is signed. Construction checks both extreme rows, so reversed, repeated and overlapping rows are valid when their extents fit. Use `byte_plane_row(data, edit plane, y)` to borrow one row. For writes, use `byte_plane_mut` and `byte_plane_row_mut(data, edit plane, y)`. Each projection temporarily opens the anchored plane and retains the data descriptor. An exclusive row suspends access through its parent until the row's last use. [Plane source](byte_plane.vive) · [ProRes pixel writer](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/prores/dsp/pixels.vive)

For example, three five-byte rows at origin 16 with pitch −8 occupy `[16, 21)`, `[8, 13)` and `[0, 5)`. The minimum backing span is 21 bytes. A 20-byte allocation falls short on row zero. [Signed 128-bit reference](tests/storage/layouts.c)

To include trailing padding, use `byte_plane_padded` or `byte_plane_mut_padded` with a `readable` width after `width`. Construction requires `width ≤ readable` and checks the full readable footprint of every row, including the last. `byte_plane_readable` and `byte_plane_mut_readable` lend the padded bytes read-only. The exclusive row exposes only the logical width. Zero height yields zero rows. Zero readable width yields an empty view at each valid row index. [Reference and native cases](tests/storage/check.py)

| Layout question | Procedure and result |
| --- | --- |
| How much backing should I allocate? | `byte_rows_envelope(width, count, stride)` returns the row-zero offset and minimal span. A span above the word range refuses. [Source](strided_range.vive) |
| How many slots contain row starts? | `affine_slot_count(origin, count, stride, width)` counts the distinct width-byte slots of the starting addresses. The stride is a signed word. An empty run returns zero. A nonempty run refuses a zero width or an address outside the word range. [Source](strided_range.vive) |
| Does my allocation fit? | `byte_rows_within(offset, capacity, width, count, stride)` returns a validity flag. Zero rows or zero width touch no bytes. [Source](strided_range.vive) |
| Do two increasing grids intersect? | `byte_rows_relation` returns 0 for separate envelopes, 1 for overlapping envelopes with disjoint active bytes and 2 for intersecting active bytes. Invalid pitches or endpoints can refuse. [Source](strided_disjoint.vive) · [Independent check](../bench/strided-range/disjoint.c) |
| Can I copy rows across a gap in the backing? | `byte_rows_readable` checks a prefix and optional suffix without scanning individual rows, even for overlapping or reversed layouts. `byte_copy_rows(prefix, suffix, dst, first, pitch, width, rows, suffix_at)` packs those rows in display order into `dst:mutbytes`. Only adjacent regions can split a row. Empty copies return zero. Refusal preserves the destination. [Row copy](strided_copy.vive) · [Bulk copy](byte_copy.vive) · [Independent check](../bench/strided-range/copy.c) |
| Can the destination have a pitch? | `byte_blit_rows(src, dst, source, sstride, target, dstride, width, rows)` validates both planes before copying. `byte_fill_rows(pattern, dst, start, stride, width, rows)` restarts the pattern in each row and refuses overlapping rows. Both retain the mutable descriptor and preserve padding. [Rectangle operations](strided_copy.vive) |

The [proof of the signed span](../../proofs/lean/ViveProofs/Arithmetic/Axis.lean)
shows that every element fits and no smaller allocation works.
The [two-result proof](../../proofs/lean/ViveProofs/Exports/Axis.lean)
checks both C calling conventions for `byte_rows_envelope`, including
empty axes and overflow. A rectangle has one such span per dimension.
For a nonempty axis, `expand AxisReach width count stride first span`
reads its three inputs once, then binds the two output places. Declare
both outputs before expanding. Use `MeasureAxis` with three more places
to keep the stride magnitude, distance between the first and last
starts, and span before choosing the first offset.

`affine_slot_count(5, 6, 3, 8)` returns 3. The starting addresses
are 5, 8, 11, 14, 17 and 20. They fall in slots 0, 1 and 2. A stride
of 16 would visit six distinct slots. Either count takes constant
time and needs no scratch space. A slot can occur in two different
runs, so adding their counts can count it twice. Use a
[bitmap](../examples/collect_once.vive) when you need to remember
which slots earlier visits reached. The
[arithmetic proof](../../proofs/lean/ViveProofs/Arithmetic/Axis.lean)
covers a single run in either direction and a zero step.

For modular index arithmetic, `wrapping_last_offset(count, stride)`
computes `(count - 1) * stride` modulo 2⁶⁴. Both operands have type
`word` or both have type `i64`. Three rows with stride −8 give −16.
A zero count gives the negated stride modulo 2⁶⁴. Use `byte_rows_envelope`
when you need an empty range for zero rows or a checked span for allocation.

For multiple axes, use [`byte_layout_envelope(width, shape, strides)`](strided_range.vive).
It borrows two `i64[]` views. Each dimension counts elements and each
signed stride is a step in bytes. The result `first, span` gives the byte
offset of element zero within the smallest enclosing span. With two-byte
elements, shape `[2, 3]` and strides `[16, -4]`, the result is `8, 26`.
The six elements occupy 12 bytes. The span includes gaps and counts
overlapping bytes once. It does not establish that the backing is readable.

Unequal ranks, negative dimensions and spans above the word range refuse.
Zero width or a zero dimension gives `0, 0` for a valid shape. Rank zero
describes one scalar and gives `0, width`.

The underlying [`MeasureLayout`](strided_range.vive) fragment requires
an indented block. It visits dimensions above one in declaration order
and supplies an axis with its step magnitude and count. On an empty
layout it returns zeros directly from the expanding procedure. Earlier
visits may already have run when a later dimension is empty or invalid.
Its empty-layout handler also catches a failed `guard` in the supplied
block. Explicit `fail` bypasses that handler.

<!-- vive:check -->
```vive
import std.strided_range (MeasureLayout)

pub fn largest_step(width:word, shape strides:i64[]):word
  let origin extent:word
  largest := 0
  expand MeasureLayout width shape strides origin extent axis
    largest = max(largest, axis.step)
  return largest
```

For the shape and strides above, `largest_step(2, [2, 3], [16, -4])`
gives 16. Changing the shape to `[2, 0]` gives 0.

### Check whether cells overlap

Import `std/strided_layout.vive` and pass an array of
`LayoutAxis` to `byte_layout_axes(out, width, shape, strides)`.
It returns `size, first, span` and writes the active axes into `out`.
Each retained axis has a nonnegative step magnitude and a count above
one. The output prefix is sorted by step, then count. The prefix is
empty when the layout is empty or every count is one. Allow one slot
per active axis and read only the returned prefix. A refusal or an
empty shape can leave partial writes in scratch.

Pass the **sorted, normalized** prefix to `layout_relation(out[..size],
width)`. It asks whether any two distinct cells share a byte at their
mathematical offsets. Its results are
`LayoutRelation::disjoint`, `overlap` and `undecided`. The answer is
exact through two active axes when the inner span fits in a word.
For additional axes, the inner span and its lattice can rule out overlap.
An unresolved residue or an unrepresentable inner span gives `undecided`.
A zero width is disjoint. Use the envelope and the allocation capacity
to check backing storage separately.

For example, two rows of three two-byte cells can have strides of 2 and
4. The rows interleave and all six cells are disjoint. Changing the row
stride to 4 makes two cells start at the same address.

Custom traversals can enclose their loop in `OrderLayoutAxes` and use
`AppendLayoutAxis` for each normalized axis. Short tables use insertion.
Larger tables call `view_sort_unstable` once if an axis arrives out of order.
[Source](strided_layout.vive) · [Caller](tests/storage/rows.vive) ·
[Independent check](tests/storage/layouts.c)

## Search and decode bytes

| Operation | Result and boundary behavior |
| --- | --- |
| `byte_find`, `byte_rfind` | Find the first match at or after a start offset, or the last match in the view. A miss returns the view length. [Source](byte_search.vive) · [Reference](../bench/byte-search/Reference.lean) · [Guarded comparison](../bench/byte-search/host.c) |
| `byte_trim_start` | Counts equal leading bytes from a borrowed view, returning the first offset whose byte differs from the given word. An empty view or a word outside 0…255 has an empty prefix. [Source](byte_search.vive) |
| `byte_trim_end` | Returns the prefix length after removing a run of equal trailing bytes. It checks the last byte first and scans longer runs eight bytes at a time. [Source](byte_search.vive) · [Word matching masks and lane selection](word_byte_lanes.vive) |
| `ascii_prefix_length` | Returns the index of the first byte ≥ 128, or the view length if all bytes are ASCII. [Source](byte_scans.vive) · [Validation](../bench/utf8/README.md) |
| `byte_common_prefix` | Counts equal bytes from the start of two borrowed views. If one is a prefix of the other, the count is the length of the shorter view. [Source](byte_scans.vive) · [First difference](../Vive/Core/Reference/Library/Bytes/Order/Model.lean) |
| `byte_difference_bounds(left, right)`, `byte_unequal_bounds(src, value)` | Return `first, after` for the smallest range containing every mismatch. Equal inputs return the length twice. The first call requires equal lengths. The second compares against a repeated byte and refuses values above 255. [Source](byte_difference.vive) |
| `byte_compare` | Unsigned lexicographic order, encoded as 0 for less, 1 for equal and 2 for greater. A proper prefix sorts first. The procedure compares borrowed views without allocating. [Source](byte_order.vive) · [Proofs and checks](../bench/byte-order/README.md) |
| `byte_rows_equal(data, origin, width, rows, pitch)` | Returns `true` if every row matches the first and `false` if any row differs. Offsets and widths are in bytes. Pitch is a signed byte displacement encoded as a word. The call refuses zero rows or any out-of-bounds nonempty row before comparing. Empty rows compare equal. Touching or overlapping rows use [one comparison of shifted ranges](../Vive/Core/Reference/Library/Bytes/Order/Model.lean). Gaps are skipped. [Source](byte_order.vive) |
| Packed keys | Store eight bytes per word, preserving lexicographic order even for prefixes with trailing zeros. Construct from a borrowed subrange, then inspect individual bytes or prefixes through a scoped reference. [Source](packed_bytes.vive) · [Prefix scans](../bench/packed-bytes/README.md) |
| `ascii_uint` | Reads from the supplied offset through the last consecutive digit. Returns the next offset, a value clamped to the caller's limit and an overflow flag. An empty digit sequence refuses with vacant outputs. [Source](ascii.vive) |
| `ascii_uint_exact`, `ascii_decimal` | The first refuses at the first overflowing digit or an empty digit sequence, leaving outputs vacant. The second also requires the digits to occupy the entire view. [Source](ascii.vive) |
| `hex_decode` | Accepts either letter case and returns the decoded byte count. Odd length or insufficient space refuses before writing. An invalid digit leaves earlier decoded bytes in the destination. [Source](hex.vive) |

Both procedures in `std.byte_scans` may reread matching bytes in their
final word. For empty or backed views with lengths below 2⁶⁴, the
[prefix reader](../Vive/Core/Reference/Library/Bytes/Scan/Reader.lean)
proves that the scans return the specified count and preserve their views
and memory on the Reference machine. The
[authored library check](../../proofs/lean/checks/Authored.lean)
reports the per-byte term of each instruction bound.

Run `./dev coverage std.byte_scans byte_common_prefix` from the repository
root for the C export. The [`renderedViews` claim](../design/checked-declarations.md#check-proof-coverage)
covers the local windows used by each group comparison in both C profiles.

### Encode Base64 or decode a prefix

The [Base64 routines](base64.vive) borrow `dst:mutbytes` and write into
its prefix. Pass the descriptor without `edit`.

<!-- vive:check -->
```vive
import std.base64 (base64_encode, base64_decode_prefix)

pub fn encode(src:bytes, dst:mutbytes): word
  return base64_encode(src, dst, "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/")

pub fn decode(src:bytes, dst:mutbytes, table:bytes) -> consumed written:word
  return base64_decode_prefix(src, dst, table)
```

Encoding uses the first 64 alphabet bytes and pads the last group with
`=`. A short alphabet or insufficient room refuses before writing.
Decoding needs a table of at least 256 bytes. For each alphabet byte,
store its zero-based index at that byte's position in the table. Map
all other bytes, including `=`, to 255. Any entry above 63 stops the
scan. `consumed` counts valid symbols even after `dst` fills.
`written` counts complete bytes stored. For `"YWJjZA=="` and a
two-byte destination, the result is `6, 2` and the destination holds
`"ab"`. The caller decides whether the remaining suffix is valid padding.

### Scan an integer prefix

Import [`ascii_unsigned.vive`](ascii_unsigned.vive) or
[`ascii_signed.vive`](ascii_signed.vive). For a package, add
`ascii_unsigned` or `ascii_signed` to its standard library modules.

<!-- vive:check -->
```vive
import std.ascii_unsigned (ascii_unsigned)

pub fn read_hex(src:bytes) -> value:word
  end, n, overflow := ascii_unsigned(src, 0, 16, 0xffffffff)
  guard end > 0, end == src.len, overflow == 0
  return n
```

`ascii_unsigned(src, start, radix, max)` returns the next byte offset,
the value and an overflow flag. Supply an all-ones mask for the desired
width. A leading minus negates a fitting magnitude modulo `max + 1`.
Overflow saturates to `max` for either sign. `ascii_unsigned_decimal(src,
start, max)` selects radix 10. `ascii_signed(src, start, radix)` returns
a signed 64-bit integer as a two's-complement word and saturates at the
corresponding signed limit.

The shared [`AsciiMagnitude` fragment](ascii_radix.vive) reads its two
limits as unsigned word encodings. For a signed 8-bit scan, pass
`i8.max` and `128`. The negative limit is a magnitude. `i8.min.bits`
sign-extends to 64 bits.

Both readers skip ASCII whitespace and accept one optional sign. Digits
include letters in either case. Radix 16 recognizes `0x` or `0X` and
radix 2 recognizes `0b` or `0B` only before a valid digit. A bare prefix
consumes just the zero. Scanning stops at the first other byte or the end
of the view, even after overflow. With no digits the result is
`(start, 0, 0)`. A start beyond the view or a radix outside 2 through 36
refuses.

## Compute with words

- [`i64_magnitude(value)`](signed_arithmetic.vive) interprets all 64 bits of a two's-complement word and returns its unsigned absolute value. For −2⁶³ the result is 2⁶³.
- [Signed division](signed_divmod.vive) reads two's-complement words. `signed_divmod` uses all 64 bits and `signed_divmod32` uses the low 32. Both return sign-extended words. The quotient truncates toward zero and a nonzero remainder has the dividend's sign. A zero divisor refuses. Dividing the signed minimum by −1 returns the minimum and zero remainder.
- `word_shift_left_exact(data, count)` reads both words and returns the exact unsigned shift or refuses with a vacant result. Counts of 64 or more refuse even for zero. Apply narrower domain limits after success. [Source](checked_word.vive)
- `word_round_mask` computes `(value + mask) & ~mask` and refuses sums above `UINT64_MAX`. The mask can have any bit pattern. For example, value 7 and mask 4 produce 11. FFmpeg uses this rule in sample and frame layouts. [Source](word_align.vive) · [128-bit reference](../bench/word-align/check.c)
- `word_gcd` computes the greatest common divisor of two unsigned words. `word_fraction` divides numerator and denominator by their GCD and refuses a zero denominator. [Source](rational.vive)
- `residue_count(first step count modulus width)` counts indices `0 ≤ i < count` with `(first + i * step) % modulus < width`. `residue_any` takes the same words and returns 1 if any index qualifies and 0 otherwise. Both refuse a zero modulus. They use the full product at the endpoint, reduce the modulus by Euclidean steps, and take logarithmic time. [Source](residue_window.vive) · [Checks](../tests/integration/integers/check.py)
- `residue_solve(delta step modulus)` solves `step * i ≡ delta (mod modulus)` for signed 64-bit inputs. It returns the smallest nonnegative index and the period. For example, `residue_solve(4 6 10)` returns `4, 5`, so the indices for `6i ≡ 4 (mod 10)` are 4, 9, 14 and so on. If the gcd of the step and modulus does not divide the offset, the call succeeds with `0, 0`. A nonpositive modulus refuses the call. `residue_mod(value modulus)` gives the remainder in `[0, modulus)` for a positive modulus. [Source](residue_window.vive) · [Checks](../tests/integration/integers/check.py)
- For repeated offsets, `residue_basis(step modulus)` returns the common factor, the inverse of the reduced step and the period. For a multiple of the factor, `residue_scale(delta basis)` gives the first index. For example, `residue_basis(-6, 10)` gives factor 2, inverse 3 and period 5. Scaling 4 gives index 1 because −6 ≡ 4 (mod 10). The ordinary queries reduce the full product of the inverse and the divided offset. `wrapping_residue_solve` and `wrapping_residue_scale` reduce its signed low word. [Source](residue_window.vive)
- For a nonzero power-of-two modulus, `expand BinaryResidueBasis step modulus shift period inverse` writes three words. The common factor is `1 << shift`. The multiplier `inverse & (period - 1)` inverts the divided step modulo the period. The inverse calculation wraps even in checked code. With step 18 and modulus 256, the factor is 2, the period is 128 and the masked inverse is 57, since 9 × 57 ≡ 1 (mod 128). [Source](residue_window.vive)
- `clz dst src` and `ctz dst src` count leading and trailing zeros. Both return 64 for zero.
- `bits_count_ones` counts set bits across the full 64-bit word. `bits_count_ones32` counts set bits in the low 32 bits and ignores the upper half. The [BitCount family](bit_count.vive) evaluates the mask and shift once per instantiation. For example, `instantiate BitCount ones32 u32.max 24` makes the 32-bit counter. Its checked specialization records both values.
- `bits_reverse8` and `bits_reverse16` reverse the low octet or halfword. The octet operation has a checked 256-entry table. [Reversal](bit_reverse.vive) · [Packed lane operations](packed-words.md)

### Bitmaps over borrowed words

[`std/bitmap.vive`](bitmap.vive) numbers bits from the least significant bit
of word zero. Bit 64 is the least significant bit of word one. For a
little-endian byte image, access each word through `LE64`. In a
[package](../design/packages.md), use `std = { modules = ["bitmap"] }`
under `[dependencies]` and omit the file import below.

<!-- vive:check -->
```vive
import std.bitmap (BitmapWords)

pub fn mark_interval edit words:mutview<word>, first stop:word
  let mask:word
  expand BitmapWords first stop i mask
    words[i] |= mask
```

The fragments capture their word inputs once. `BitmapWords` visits the masks for `[first, stop)` in ascending word order.
Empty and reversed intervals skip the body. The example marks a range in
the caller's storage. A short view refuses at the first missing word.
Earlier words have already received their masks. For example, marking
`[63, 65)` in a one-word view sets bit 63 before the access to word one
refuses.

`expand BitmapEdges first stop left right head tail` computes the two
boundary words independently. `left` contains `first`, and `right` contains
`stop - 1` with unsigned wraparound. `head` selects bits from `first`
upwards and `tail` selects through `stop - 1`. When both edges of a forward
interval share a word, its mask is `head & tail`.

For evenly spaced bits, use `expand BitmapStridedWords first count stride i mask`.
The body runs once per touched word. With `first = 62`, `count = 3`
and `stride = 2`, it sees bit 62 in word zero, then bits 0 and 2 in
word one. A zero count skips the body. A zero stride with a positive
count selects the first bit once. If advancing would overflow, the
operation refuses after visiting the earlier masks. A `break` stops
before that advance. See the [complete visitor](../tests/integration/integers/strided-bitmap.vive).

Use `expand BitmapAssign cells first stop value` to set or clear an interval
of bits in 64-bit words. A nonzero value sets the bits. Writes proceed in
ascending word order. If a word is absent, the operation refuses after
updating the earlier words. `expand BitmapHas cells first stop value found`
searches for a set bit when `value` is nonzero and a clear bit otherwise.
It tests the first word, then the last, then the interior. A match in the
first word finishes the search. An absent last word can cause refusal before
an interior match. Both operations treat `first >= stop` as empty.

`bitmap_contains(words, bit)` returns `true` if the bit is set.
`bitmap_exchange(words, bit, value)` sets the bit for nonzero `value`
or clears it for zero and returns the previous bit as a `word`.
The optional last argument `base` selects the bitmap's first word
within a larger view. Both calls refuse if `base + bit / 64`
overflows or that word is absent. An exchange publishes its write after
this check. The [job scan](../examples/collect_once.vive) uses the old
bit to charge each match once.

`expand BitmapSet cells index` sets one bit in a word view. Write
`instantiate WordBitmap Seats 2 occupied share_a_seat` to name a two-word
array and two operations. `occupied(&row, index)` returns `true` when that bit
is set. `share_a_seat(&row, wanted)` succeeds when at least one position
is set in both arrays. `BitmapSet` and `occupied` refuse if the index
exceeds the array's last bit. [Integer example](../tests/integration/integers/kernels.vive)

Use `BitmapMark` when you need to decide what to do *before* setting a
bit. It infers the cell width from the view. For example, count new
positions in a byte bitmap with a checked addition.

<!-- vive:check -->
```vive
import std.bitmap (BitmapMark)

pub fn count_new edit seen:mutbytes, positions:word[] -> count:word ! count
  count = 0
  let present:bool
  for bit in positions
    expand BitmapMark seen bit present
      if !present then count += 1
```

An out-of-range bit refuses before the body runs. On fallthrough, the
fragment sets the bit and preserves any other bits the body changed.
An early exit skips that last write. For example, `guard !present`
rejects duplicates. The same fragment works on words and on packed
cells such as `mutbytes<u24be>`, where bit 24 starts the second cell.

If several exports call the same small operation, inspect the package’s
native plan. A hot loop can import the body while a one-call wrapper
still calls a separate worker. To let the C compiler specialize a
wrapper that always sets or clears a bit, list the wrapper’s export
in [`native.local`](../design/packages.md#compile-a-host-export-with-its-callees).

`expand CoverShifts count step shift` builds a union of translated copies
from one initial copy. In the body, combine the current union with itself
translated by `shift`. The resulting set covers translations by
`0, step, ..., (count - 1) * step` modulo 2^64. Each iteration
doubles the prefix or finishes the partial last group. A `continue` in the
body advances to the next shift. Counts zero and
one skip the body, so handle an empty set at the call site.

### Sets of byte values

A [`ByteSet`](byte_set.vive) uses four words. Values and offsets wrap
modulo 256. Counts and lengths use the full unsigned word. Both
`byte_set_contains` and `byte_set_intersects` return `bool`.

<!-- vive:check -->
```vive
import std.byte_set (byte_set_singleton as singleton, byte_set_contains, byte_set_cover, byte_set_intersects)

methods byte_set_contains as contains, byte_set_cover as cover, byte_set_intersects as intersects

pub fn main()
  starts := singleton(250)
  starts.cover(3, 5)
  guard starts.contains(4), starts.intersects(254, 3)
```

The three starts are 250, 255 and 4. The query checks 254, 255 and 0,
so it hits 255. Start with `ByteSet(..0)` for an empty set.
`starts.insert(x)` returns 1 for a new member and 0 for a duplicate.
`translate(starts, d)` returns a shifted copy.

`starts.cover(n, d)` unions the copies shifted by 0, d, …, (n−1)d.
It doubles the covered prefix until the requested count or a full cycle.
A count of zero clears the set. `intersects` with length zero misses
every set. Lengths of at least 256 match every nonempty set.
[Set checks](../tests/integration/integers/check.py)

### Unsigned limb remainders

Select `word_product` for unsigned integers stored in `view<u32>`, least significant
limb first. `limb_length(words)` counts the limbs through the highest nonzero
one. `limb_remainder(dst, dividend, divisor)` uses the result span as
working storage and zero-extends the remainder through its end. The span must
hold the smaller of the two significant lengths. A short span or a zero divisor
refuses before the first store. `limb_remainder_u32(dividend, divisor)` takes
a single `u32` divisor and returns the remainder as a `u32`. [Implementation](word_product.vive)

Here `[0,0,1]` represents 2⁶⁴ and `[1,1]` represents 2³² + 1.
The remainder is `[1,0]`. Widen the high limb to a word before shifting it.

<!-- vive:check -->
```vive
import std.word_product (limb_remainder)

pub fn main():word
  dividend:u32[3] := [0,0,1]
  divisor:u32[2] := [1,1]
  dst:u32[2] := ..0
  limb_remainder(dst[..], dividend[..], divisor[..])
  return (word(dst[1]) << 32) | dst[0]
```

For example, the limbs `[5, 1]` represent 2³² + 5. Dividing by `[3, 1]`
leaves `[2, 0]` in a two-limb destination. No scratch allocation is needed.

## Compare floating-point encodings

Use [ieee_order.vive](ieee_order.vive) for comparisons on raw words. `f32_bits_eq`, `f32_bits_lt` and `f32_bits_le` return 0 or 1. Both zeros compare equal. Any NaN makes the predicate false. `f32_bits_min_number` and `f32_bits_max_number` return the numeric operand if exactly one operand is NaN, including a signaling NaN. Two NaNs give the canonical positive quiet NaN. For opposite zeros the minimum is negative and the maximum positive.

The `f32_bits_` functions read only the low 32 bits of each floating encoding. The matching `f64_bits_` functions use the whole word. Both preserve subnormals and leave floating-point status flags untouched. [Behavioral checks](../tests/integration/ieee_bits/order.py)

Run `./dev check loops --match ieee_bits/order.py` from the repository root to
build and test these comparisons. Use `--match ieee_bits` for the full
[IEEE encoding suite](../tests/integration/ieee_bits/check.py).

If either NaN should propagate, use `f32_bits_minimum(x, y)` or
`f32_bits_maximum(x, y)` from [`ieee_bits`](ieee_bits.vive). Either NaN
produces the canonical quiet NaN without raising floating-point exceptions.
For a runtime choice use `f32_bits_extremum(x, y, minimum)`. A nonzero
`minimum` selects the smaller value. All three forms order negative
zero below positive zero. An ordinary tie keeps the entire right word.

Pass a final `1` to replace a selected subnormal or zero with just its
sign bit. The comparison still uses the original operands. These
operations work with the `f16`, `bf16`, `f32` and `f64` prefixes.

For one key per number, use `f32_bits_compare_key(raw, 0xffffffff)`.
It places all NaNs last and ties the two zeros. A third argument of
`1` orders `-0` just before `+0`. Use the same zero policy for all
keys in a comparison because it also shifts the negative ranks.

The second argument is the key for any NaN. Both precisions return
that whole word unchanged. Use `0` to place NaNs first, or
`f32.bit_mask` or `f64.bit_mask` to place them last. Other values
can tie a number. Keep the original value alongside the key if you
need to recover its exact bits.

For sorting, `key := f32_bits_sort_key(raw)` gives each encoding a
distinct unsigned rank. Negative NaNs precede negative infinity,
`-0` immediately precedes `+0`, and positive NaNs follow positive
infinity. The order distinguishes NaN payloads. Use `f32_bits_lt`
when a NaN must make the comparison false.

After selecting a rank, use `raw := f32_bits_from_sort_key(key)` or
`f64_bits_from_sort_key(key)` to recover the original encoding. Both
directions preserve every bit within the chosen width, including the
sign of zero and the sign and payload of a NaN.
[Round-trip proofs](../../proofs/lean/ViveProofs/Arithmetic/Order/Result.lean)

### Find the smallest or largest number in a sequence

For a reduction, keep only the best unsigned key. Convert each input
once and decode the winner at the end.

<!-- vive:check -->
```vive
import std.ieee_order (FloatNumberKey, f32_bits_from_sort_key)

instantiate FloatNumberKey rank u32 f32.inf.bits

pub fn minimum(values:u32[]):word
  best:u32 := 0
  for x in values
    best = max(best, rank(x, u32.max))
  if best == 0 return f32.nan.bits
  return f32_bits_from_sort_key((best ^ u32.max).bits)
```

For a maximum, pass zero to `rank` and decode `best.bits` directly.
In both directions, a NaN contributes zero. If the sequence is empty
or contains only NaNs, the example returns a canonical NaN. Negative
zero ranks immediately below positive zero.

The family takes the name of the key function, an unsigned storage
type or its alias, and the encoding of positive infinity. The family
converts that word to the storage type for comparison. For example, use
`instantiate FloatNumberKey half u16 0x7c00` for binary16.
The sign must occupy the top bit, and larger magnitudes than infinity
must denote NaNs. Supply zero or the storage type's maximum as the
second argument to the generated function.

Inside a loop, `expand FloatSortKey key raw F` and
`expand FloatSortBits raw key F` perform these operations in the caller.
Each reads its input once and masks it to the width of `F`. Choose
`u16` for raw binary16 or bfloat16 encodings.

Use [ieee_bits.vive](ieee_bits.vive) to classify encodings with integer operations.
`f64_bits_ge(x, y)` returns 1 when `f64.from_bits(x) >= f64.from_bits(y)`
and 0 otherwise. Both zeros compare equal and either NaN makes it false.
`f32_bits_is_nan(raw)` is true for a quiet or signaling NaN.
`f32_bits_canonical(raw)` replaces any NaN with `f32.nan.bits`. It returns
the original word for every other encoding, including both zeros and both
infinities. The same operations are available for `f16`, `bf16` and `f64`.
Each predicate examines the low bits of its encoding. For example,
`f16_bits_is_nan(0xbc007c01)` returns `true`. The canonical half NaNs are
`0x7e00` for binary16 and `0x7fc0` for bfloat16. Each format's
`_bits_is_finite` is true for finite encodings, including subnormals.
Both classifiers return `bool`. For example,
`!f16_bits_is_finite(raw) && !f16_bits_is_nan(raw)` tests for either
infinity. Use `word(f16_bits_is_nan(raw))` to select a `word` worker.
For a floating-point variable `x`, pass `x.bits`. Call
`f32_view_finite(data)` to reject a byte view containing infinity or NaN
in any complete little-endian binary32 field. It ignores a trailing partial field.

`f32_bits_flush(raw)` maps a subnormal to the zero of the same sign.
Choose the [binary32 operation](../design/packages.md#flush-subnormal-operands-in-a-separately-rounded-product-and-sum)
that matches how the caller handles intermediate results.

| Calculation | Scalar function | Reusable row |
|---|---|---|
| Add two values. Flush subnormal inputs and let the caller's mode govern the result. | `f32_add_flushed_inputs` | `FlushedAddRows` |
| Multiply, then add. Round separately and flush subnormal inputs and both results. | `f32_bits_mul_then_add_flush` | `FlushedProductRows` |

Write the traversal once. In the [pair sum](../tests/integration/packages/ambient/client.vive),
the kernel chooses how to read each pair and where to store the sum.
It calls the supplied addition in the same order with or without a
scoped native callback.

For native floating-point inputs, `ambient fn below = f32.region_expr x0 < x1` produces a 0/1 word. An eligible loop can store it directly. A predicate that controls loop geometry, a comparison marked `ordered` or a short-circuit formula keeps the scalar path. The native loop determines exception flags. For example, Clang 18 on x86 can raise `FE_INVALID` for a quiet NaN in a vectorized comparison and leave it clear in a scalar comparison. Use `call_expr` for strict scalar evaluation. [Loop example](../tests/integration/ambient_region/integers.vive)

## Convert numeric encodings

The [compact_float_bits](compact_float_bits.vive) module converts raw FP8 codes
with a configurable exponent. For example, `fp8_bits_to_f32_bits(0x38, 4, 7, 1)`
returns `0x3f800000` (one in binary32). Pass the exponent width, bias and range
extension flag. Use widths 1 through 6. Sign-extend the signed 32-bit bias
to a 64-bit word, so a bias of −1 is `0xffffffffffffffff`.
IEEE layouts reserve the last exponent for infinity and NaNs. Range extension
keeps the last magnitude for NaN and uses its other codes for finite values.
`f32_bits_to_fp8_bits(bits, width, bias, extend, saturate)` rounds to nearest
with ties to even. A saturation flag of one maps overflow and infinity to the
largest finite magnitude. Both directions preserve the sign of zero and quiet
NaNs with the source sign. `instantiate FP8Conversions(read, write)` declares
the same operations under local names.

Use `NarrowFP8Row` for packed binary32 inputs. The count is in cells.
Each cell reads four little-endian bytes and writes one byte using the
same format parameters and rounding as `f32_bits_to_fp8_bits`.

<!-- vive:check -->
```vive
import std.compact_float_bits (NarrowFP8Row)

pub fn narrow_row(output:mutbytes, input:bytes, n width bias extend saturate:word)
  expand NarrowFP8Row n output input width bias extend saturate
```

A zero count succeeds. If either view ends early, the operation refuses
and retains the stores through the last complete input and output pair.

Use `fp8_nominal_bits(raw, width, extend)` to decode a single byte
with width 4 and bias 7 or width 5 and bias 15. Other widths refuse.
`DecodeFP8Cells` decodes short rows directly. For longer rows it builds
one table of all 256 byte values in the requested layout and shares
it across the inputs. List each input with the name for its binary32
bits. At every index, the fragment reads all inputs in list order, then
runs the body. A short input stops the loop after the last complete set
of reads.

<!-- vive:check -->
```vive
import std.compact_float_bits (DecodeFP8Cells)

pub fn widen_row(edit output:mutbytes, input:bytes, n width bias extend:word)
  let bits:word
  expand DecodeFP8Cells n i [input bits] width bias extend
    output.u32le[i] = bits
```

Use `fp8_decode_table` to obtain the entire alphabet for one format.

<!-- vive:check -->
```vive
import std.compact_float_bits (fp8_decode_table)

pub fn decode_one():u32
  table := fp8_decode_table(4, 7, 1)
  return table[0x38]
```

The selected cell is `0x3f800000`, the encoding of 1. The table has type
`u32[256]` and holds the same bits as the scalar conversion for
each unsigned byte, including the sign of a NaN. Width 4 with bias 7 and
width 5 with bias 15 use tables evaluated at compile time for both settings
of `extend`. For either width, any nonnegative bias that keeps the
smallest nonzero value normal in binary32 can reuse that table. The
decoder shifts the exponent of each finite nonzero value by the bias
difference. Other formats build each entry with the scalar conversion.

For a custom widening loop, write
`expand AlignCompactMagnitude precision headroom result mag offset fraction`.
It normalizes `mag` by at most `headroom` bits, adjusts the bias by
`offset` and writes `result` at the destination fraction width `precision`.

`CompactFloatDecoder(fraction, top, offset, infinity, nan, mask, negative)`
describes a field with up to seven fraction bits. `top` is the sign bit,
`offset` is the nonnegative destination bias minus the source bias, `infinity`
names the infinity magnitude, and `nan` is the start of the NaN interval.
Set either endpoint to `top` to disable it. For sign-magnitude codes, use
`mask = 2 * top - 1` and `negative = 0`. Signed bytes use the layout
`(8, 256, 7 + destination_bias, 256, 256, 255, 128)` to convert two's
complement to sign and magnitude first. `decode_compact_bf16(code, layout)`
flushes subnormal results to signed zero. `decode_compact_e4m3` and
`decode_compact_e5m2` round to nearest with ties to even. The three methods
map NaNs to the positive quiet code of the destination.

`encode_compact_bf16(bits, layout)` takes a BF16 encoding zero-extended
to a word in `0..65535` and a
`CompactFloatEncoder(fraction, first, top, overflow, neg_overflow, nan, neg_nan)`.
Choose up to six fraction bits and the first normal exponent in the BF16 bias
domain. For signed E4M3 with bias 7 the first normal is 121. `top` is the sign
bit. Magnitudes that round to `overflow` or above use the selected signed
overflow code. The last two fields specify output codes for each sign of NaN.
`instantiate CompactFloatCodec(Decoder, Encoder, read, write)` declares both
layouts, `read_bf16`, `read_e4m3`, `read_e5m2` and `write` under local names.

These layouts decode E4M3FN to BF16 and encode it back with saturation.
The decoder applies a bias difference of 120. The encoder puts the first
normal at BF16 exponent 121, saturates at ±448 and reserves 127 and 255
for signed NaNs. This example returns `0x3f80` and `0x38`.

<!-- vive:check -->
```vive
import std.compact_float_bits (
  CompactFloatDecoder, CompactFloatEncoder, decode_compact_bf16, encode_compact_bf16
)

pub fn round_trip() -> bits code:word
  decoder := CompactFloatDecoder(3, 128, 120, 128, 127, 255, 0)
  encoder := CompactFloatEncoder(3, 121, 128, 126, 254, 127, 255)
  half := decode_compact_bf16(0x38, decoder)
  return half, encode_compact_bf16(half, encoder)
```

Select the [binary16](binary16.vive) standard module for IEEE half-precision conversions. Inputs use the low 16 or 32 bits for binary16 and binary32, and the whole word for binary64. Widening is exact for finite values and infinities. `f16_bits_to_f32_bits` preserves NaN sign, payload and signaling. `f16_bits_to_quiet_f32_bits` also sets the quiet bit. `f16_bits_to_canonical_f32_bits` returns `0x7fc00000` for every NaN.

`f32_bits_to_f16_bits` and `f64_bits_to_f16_bits` round once from the input precision to nearest with ties to even and gradual underflow. Overflow yields signed infinity and every NaN yields `0x7e00`. `f32_bits_to_raw_f16_bits` and `f64_bits_to_raw_f16_bits` preserve the NaN sign and high ten fraction bits. They set the fraction to 1 when all ten are zero. These helpers preserve signed zero and use integer operations independent of the host floating-point environment.

The [binary16_rows](binary16_rows.vive) module uses little-endian views. `f16_to_f32_words(dst)` widens each low halfword in place, preserving signaling NaNs. `f32_to_f16_words_inplace(dst, upper)` narrows each word in place, filling its high half with `upper`. It rejects an incomplete word or an upper half greater than 65535 before writing. Other operations use disjoint views. `f16_to_f32_row(dst, src, stride)` widens one halfword per complete destination word. The input byte stride can be zero, and the final element needs only two readable bytes. The `f16_to_quiet_f32_row` and `f16_to_canonical_f32_row` variants use the corresponding NaN policies. `f32_to_f16_row(dst, src)` narrows a complete dense row. `f32_to_f16_words(dst, src, upper)` puts the half in the low 16 bits of each destination word and fills the high 16 bits with `upper`.

`f16_pairs_to_canonical_f32_rows(dst, src)` splits pairs of halfwords into two consecutive rows of canonical binary32 values. For `n` pairs, supply exactly `4*n` source bytes and `8*n` destination bytes. The low halves fill the first row and the high halves fill the second. Invalid lengths leave the destination unchanged.

`f16_pairs_to_canonical_f32_blocks(dst, src, columns)` applies this split to each row of `columns` pairs in order. Supply a positive column count, a whole number of source rows and twice as many destination bytes.

The checked [float16_rows](float16_rows.vive) module and the native [binary16_rows](binary16_rows.vive) module expose the same operations. `convert_float16_rows(dst, src, rows, count, pitch, step, policy)` converts a rectangle of little-endian cells between binary32 and binary16 or BF16. `pitch` and `step` are signed byte strides between rows and columns. A zero stride broadcasts. Pass the source view starting at its lowest byte. For three rows of 17 binary16 cells, `pitch = i64(-34).bits` and `step = 2` read the last row first and preserve column order. The result is packed in row order. Both buffers must cover the complete rectangle before the first write. Empty rectangles succeed.

`f16_to_signed_nan_bf16_row(dst, src)` converts a packed binary16 row directly to BF16. Both views must have the same even byte length. Empty rows succeed. Rounding is to nearest with ties to even. Zeros and infinities retain their sign. NaNs become `0x7fc0` or `0xffc0` according to the input sign. For one cell, use `f16_bits_to_signed_nan_bf16_bits(bits)` on the low 16 bits of a word.

`f16_to_finite_bf16_row(dst, src)` writes the same row and then refuses if any input was infinite or NaN. Invalid lengths leave the destination unchanged in both operations. For example, the halfwords `0xfc01, 0x8000` produce `0xffc0, 0x8000` even when the finite policy refuses. The native module can use AVX-512 BF16 or little-endian AArch64 BF16 instructions on rows of at least 16 cells. Both paths preserve floating-point settings and flags.

Choose a `Float16Map` member named for its scalar conversion, such as `Float16Map::f32_bits_to_raw_f16_bits`, or construct the policy with `float16_map(bfloat, widen, retain)`. Set `bfloat` for BF16 and `widen` to produce binary32. The default NaN is positive and quiet. With `retain`, widening preserves every bit, narrowing to binary16 retains sign and the high ten fraction bits with a minimum NaN fraction of 1, and narrowing to BF16 preserves sign with a canonical quiet payload. `convert_float16_inplace(dst, policy)` reads whole words. Widening converts each low halfword to a full word. Narrowing packs the halfwords at the start and preserves the remaining bytes. `Float16Map::boxed_f16` writes a canonical half in the low bits of a zero-extended word.

For a source containing the binary32 signaling NaN `0xff800001`, these calls write binary16 `0xfc01` to `retained` and `0x7e00` to `canonical`.

```text
convert_float16_rows(retained, src, 1, 1, 0, 4, Float16Map::f32_bits_to_raw_f16_bits)
convert_float16_rows(canonical, src, 1, 1, 0, 4, Float16Map::f32_bits_to_f16_bits)
```

The [conversion certificates](../../proofs/lean/checks/Numeric.lean) cover the scalar conversions to and from binary32 for every input encoding. The [row tests](../tests/integration/ieee_bits/binary16.py) compare direct binary16 to BF16 conversion with exact widening followed by nearest-even rounding on all 65,536 inputs. Choose `float16_rows` to use these operations without an assembly provider.

The checked module’s [C export report](../design/checked-declarations.md#check-proof-coverage) marks `renderedViews` and `renderedExport` as `proved` for all three in-place operations with loop lowering disabled. Run `./dev coverage core/std/float16_rows.vive convert_float16_inplace --without loop-lowering` or substitute `f16_to_f32_words` or `f32_to_f16_words_inplace`. These claims apply to the selected scalar workers.

The native module needs `asm:std@1/binary16_rows.vive`. This grant trusts the kernel's instructions and memory accesses. Its x86-64 provider uses AVX-512F with floating exceptions suppressed and checks each signed step against the gather index width. On little-endian AArch64, NEON widens contiguous rows of eight or more F16 cells, including rows with padding or a negative pitch. It also splits F16 pairs in groups of four. With Arm BF16 support, `Float16Map::f32_bits_to_signed_nan_bf16_bits` narrows contiguous columns in groups of eight, with gradual underflow and nearest-even rounding. The kernel can handle padding and reversed rows. It needs at least 512 cells in total to amortize saving and restoring floating-point state. All three operations preserve the caller’s settings and flags. Other shapes and hosts use the scalar conversions when no provider applies. Giving a contiguous BF16 input its natural element stride lets the native compiler vectorize the bit operations. The width and NaN policy are fixed for the entire traversal. [Shared operations](float16_rows_api.vive) · [Behavioral checks](../tests/integration/ieee_bits/binary16.py)

### Convert integer and binary32 rows

The [native/f32_integral_rows](native/f32_integral_rows.vive) module rounds little-endian binary32 words
with a fixed direction and preserves the caller’s floating-point controls
and flags. `f32_floor_flush_row(dst, src)` flushes subnormals to signed zero,
rounds downward and canonicalizes NaNs. `f32_to_i32_nearest_even_row(dst, src)`
rounds to the nearest signed integer, saturates at the i32 endpoints and
maps NaNs to zero. Give the worker two views of the same length or
an empty source to edit the destination in place. A partial cell or
mismatched length refuses before writing.

The module needs the grant `asm:std@1/native/f32_integral_rows.vive`.
It uses the scalar calculation if the row or target does not support
the batch operation.

In a package, choose [int32_rows](int32_rows.vive) for checked conversions. It uses integer arithmetic and needs no grants. `convert_int32_rows(dst, src, rows, count, pitch, step, width, policy, direction)` reads little-endian fields into packed rows. The source starts at its lowest byte. Signed byte strides, broadcast and preflight have the same meaning as in `convert_float16_rows`. Width is 8, 16, 32 or 64 bits on the variable-width integer side. The other side always occupies four bytes.

- `int32_read_map(signed, floating)` reads an integer of the given width. For integer output it sign-extends or zero-extends and keeps the low 32 bits. For floating output it rounds directly to binary32, including for 64-bit inputs.
- `int32_write_map(floating, input_signed, signed)` reads binary32 or a signed or unsigned 32-bit integer. It rounds floating inputs and clamps the result to the output range. Infinities select their respective endpoints. NaNs select the upper endpoint.
- `Int32Map::f32_via_f64_to_unsigned` and `Int32Map::f32_via_f64_to_signed` promote binary32 to binary64, round and clamp to the requested integer width. With `Int32Rounding::Ambient` the promotion observes the host's controls for subnormal inputs and signaling NaNs. Rounding has binary64 `nearbyint` semantics, suppressing inexact exceptions. Each earlier store is visible before a trap. With an explicit direction the promotion is exact and the checked result equals direct binary32 saturation.
- `convert_int32_inplace(dst, width, policy, direction)` takes a write policy and width 8, 16 or 32. It packs a whole number of 32-bit cells into the prefix of `dst`, preserving the suffix.

Choose one of the named `Int32Map` operations directly or use the selectors above. `IntegerRounding` provides `NearestEven`, `TowardZero`, `Upward` and `Downward`. The checked conversions preserve subnormals and floating status.

With loop lowering disabled, the [C export report](../design/checked-declarations.md#check-proof-coverage) marks `renderedExport` as `proved` for both checked conversions. Run `./dev coverage core/std/int32_rows.vive convert_int32_inplace --without loop-lowering` or use `convert_int32_rows` to see the claims and assumptions for that scalar worker.

When defining a row provider, forward the kernel's workers with
`instantiate Int32Layout(ambient_integer, true, [int32], ..)`. The
[native module](native/int32_rows.vive) supplies the vector shapes, signed and
unsigned conversions, binary64 promotion, rounding and exception-mask
query. Only the two direct binary32 store policies need the shape
with `nearby = 1`. It rounds before saturating when the output cells
are 64 bits wide and the input stride differs from four bytes. The
portable layout uses only the checked conversions.

The [integer](int32_rows_api.vive) and [half](float16_rows_api.vive)
conversions share the [`PackedCells` fragment](strided_range.vive).
For another conversion, supply an output format and a constant
input width in bytes, as in `expand PackedCells u32le 2 ..`. Here `..`
passes `dst`, `src`, `count`, `offset`, `step` and two writable words,
`at` and `bits`. The body reads the cell at byte offset `at` and
sets `bits`. It can still use a caller's
`first` or `i` to compute the converted value. Use width zero to omit a
separate loop for contiguous input. A zero input stride still
broadcasts a single conversion when the source is separate. If the
destination is short, the fragment writes each complete cell that fits
before refusing. The public row functions check the entire layout first.

The [AVX-512 traversal](native/avx512_rows.vive) computes the last
group's mask once for all rows. For a separate, repeated source it
can convert one group per row and repeat those stores. This includes
widening a single two-byte input into a row of 16 or more words. An
in-place traversal reads the source again after each group of writes.

Pass the bits of a signed stride in a word. For a typed `i64`
argument, use `step.bits`. For a backward step of two bytes, use
`i64(-2).bits`. A bare `-2` in a word argument would refuse under
checked arithmetic. This example reads two rows of 17 signed halfwords in reverse column order and writes 34 binary32 values.

```text
convert_int32_rows(dst, src, 2, 17, 34, i64(-2).bits, 16, Int32Map::signed_to_f32, IntegerRounding::NearestEven)
```

The [native module](native/int32_rows.vive) offers the same operations. Grant `std@1/native/int32_rows.vive` and `asm:std@1/native/int32_rows.vive` to use `Int32Rounding::Ambient` or its direct forms `ambient_int32_rows` and `ambient_int32_inplace` with the direction argument omitted. These apply the host's rounding and subnormal controls. They can set floating exception flags and trap. For each policy the x86 provider processes 16 smaller cells with AVX-512F or eight wide cells with AVX-512DQ. The [shared traversal](strided_range.vive) checks the source extent and packed output size. It joins adjacent rows and visits a negative stride from its high end. For direct strided binary32 conversion to a 64-bit integer, the provider rounds before checking the range. For the promoted policy a quiet comparison observes the input flags before integral rounding. Every fractional binary32 input has an exactly representable rounded integer, so the provider can round in binary32. With invalid or denormal traps enabled it uses scalar promotion in order. For 64-bit input with precision traps enabled, each conversion publishes its result in order. Other targets use the scalar host operations. A nonempty checked call refuses the ambient direction.

On little-endian AArch64, the native ambient conversion uses NEON for a contiguous binary32 input and 32-bit integer output, including in-place rows. It rounds four lanes at a time in the current direction, clips them before the integer conversion, and handles the last one to three cells individually. When invalid or input-denormal traps are enabled, the scalar path publishes each preceding store in order.

`if try native_int32_load_inplace(dst, count, step, width, policy)` requests the native 16-cell read policy on the edited view. Use widths up to 32. Each group of at most 16 reads precedes its stores, so a later group can read bytes written by an earlier group. For short fields the stride must equal their size. Unavailable providers and insufficient capacity refuse before the first store. [Shared policies](int32_rows_api.vive) · [Behavioral checks](../tests/integration/ieee_bits/int32_rows.py)

The [scalar proof](../../proofs/lean/ViveProofs/Exports/Conversion/IntegerToF32.lean)
covers `integer_to_f32_bits` on every signed and unsigned 64-bit
input for all four explicit rounding modes. It checks the binary32
word written by the generated C export. The native row providers,
exception flags, traps and partially written rows have separate
behavioral tests.

### Convert BF16 encodings

Use `import std.bfloat16 as bf` for conversions on the low 16 or 32 bits of a word. These procedures operate on the stored bits independently of the host floating-point environment. [BF16 API](bfloat16.vive)

| Word conversion | Little-endian row conversion | Result |
| --- | --- | --- |
| `bf.widen_bits` | `bf.widen_bits_row` | Exact binary32 encoding, preserving NaN sign, signaling bit and payload |
| `bf.widen_canonical` | `bf.widen_canonical_row` | Exact widening with every NaN mapped to `0x7fc00000` |
| `bf.widen_flush` | `bf.widen_flush_row` | Signed zero for subnormal BF16 input, then canonical widening |
| `bf.narrow` | `bf.narrow_row` | Nearest BF16, ties to even, with every NaN mapped to `0x7fc0` |
| `bf.narrow_flush` | `bf.narrow_flush_row` | Signed zero for subnormal input, then ordinary narrowing |

The flush form examines the input exponent before rounding. It maps
binary32 `0x007fffff` to `0x0000` and `0x807fffff` to `0x8000`.
Ordinary narrowing rounds these inputs to the smallest normal BF16
of the corresponding sign. The flush form canonicalizes all NaNs,
including low payloads, to `0x7fc0`.

The scalar calls take `bits` and return `result`. The row names re-export
the [complete row conversions](bfloat16_bits.vive), so coverage reports
their names in `std.bfloat16_bits`. The flush form of widening sends BF16
`0x807f` to binary32 `0x80000000` and `0x8080` to `0x80800000`.

The [conversion laws](../../proofs/lean/ViveProofs/Arithmetic/BFloat16/Result.lean)
cover every input word. The [row model](../../proofs/lean/ViveProofs/Libraries/Authored/Numbers/Rows/Model.lean)
uses the same law at each position and leaves the destination unchanged
when the lengths disagree.

Use `bf.narrow_finite_row(dst, src)` when every result must be finite.
It uses the same ties-to-even rounding, including subnormals. The row
refuses if an input is a NaN, an infinity or a finite value that rounds
to infinity. It checks the largest input magnitude while writing the
converted row, so discard the destination on value refusal.
[Magnitude limit](../../proofs/lean/ViveProofs/Arithmetic/BFloat16/Round.lean) · [Reference model for both exits](../../proofs/lean/ViveProofs/Libraries/Authored/Numbers/Rows/Finite/Model.lean)

Ordinary narrowing preserves signed zero, supports gradual underflow and rounds overflow to signed infinity. Row calls take an exclusive destination and disjoint source. Incomplete elements or unequal element counts refuse before writing. With `nativeC` built and Clang available, run `python3 tests/integration/bfloat16/check.py` from `core/`. Add `--exhaustive` to cover every binary32 encoding. [Native check](../tests/integration/bfloat16/check.py)

### Pack two planes of BF16 values

Select `bfloat16_rows` for the little-endian layouts below. Their
checked conversions validate the input and output extents before writing.
To use the same operations with vector groups, select `native/bfloat16_rows`
and grant `asm:std@1/native/bfloat16_rows.vive`. On x86-64, widening uses
AVX-512F and narrowing uses AVX-512 BF16. Interleaving also needs AVX-512BW.
On little-endian AArch64, the join rounds eight pairs at a time using
NEON integer operations, preserving the caller's FP controls and status.
Unsupported hosts and partial groups use the portable loops. The native module also exports
`native_f32_to_bf16_flush_row(dst, src)` for a dense BF16 output.
Both modules round to nearest, ties to even, and flush subnormal inputs.

| Operation | Layout |
| --- | --- |
| `f32_to_bf16_flush_words(dst, src, upper)` | Each 32-bit output holds a BF16 followed by the supplied 16-bit `upper` |
| `bf16_to_f32_flush_words(dst, src, half)` | Widen half `0` (low) or `1` (high) of each 32-bit input |
| `f32_to_bf16_flush_pairs(dst, low, high, columns, pitch)` | Join corresponding entries from two binary32 rows. Each output word holds the low and high BF16 values in that order. |
| `bf16_pairs_to_f32_flush_rows(dst, src, columns)` | Expand each row of paired words to a row of widened low halves followed by a row of widened high halves. |

Both `_words` operations require equal source and destination byte lengths
divisible by four. Their `_inplace` forms take the destination and final
parameter. For paired operations, `columns` is a positive number of pairs
per row. The join fills complete destination rows and advances both source
views by `pitch` bytes per row. The split consumes complete source rows
and fills exactly twice their byte length.
The [portable](bfloat16_rows.vive) and [native](native/bfloat16_rows.vive)
providers instantiate [`BfloatLayouts`](bfloat16_rows_api.vive).
The family checks the byte lengths before passing a whole word buffer
to its private conversion fragments.

For example, two planes can have padding after each source row.
Store the number of columns and the distance between row starts in
one record. Both providers accept the same call.

<!-- vive:check -->
```vive
import std.bfloat16_rows (f32_to_bf16_flush_pairs)

pub record Grid columns pitch:u32 derive copy forget
pub fn pack(edit dst:mutbytes, low high:bytes, grid:Grid)
  f32_to_bf16_flush_pairs(dst, low, high, ..grid)
```

With three columns and a pitch of 16 bytes, two rows read bytes
0–11 and 16–27 from each plane and fill 24 bytes of `dst`.
If either plane is short, the call refuses and leaves `dst` intact.
[`..grid`](../../surface/SYNTAX.md#forward-arguments-by-name)
reads `columns` and `pitch` from `grid` and widens them to words.

### Convert between integers and floats

Use `f32(x)` or `f64(x)` to round a typed integer once to the nearest representable number, ties to even. For a word containing a signed 64-bit encoding, `i64_to_f64(x)` computes `f64(i64.from_bits(x))`. It handles `INT64_MIN` exactly and maps zero to +0. For a narrower encoding, use its width, as in `f64(i16.from_bits(x))`. Native callers use the [IEEE execution profile](../design/ieee/README.md). [Source](int_float.vive)

From a built `core/` checkout, run `python3 bench/ieee/signed64/check.py --out /tmp/vive-signed64`. The [runner](../bench/ieee/signed64/check.py) checks the [Reference proof](../bench/ieee/signed64/Signed.lean) against the library source and compares Reference and native results to an independent bit oracle. The native probes require Clang 18 and GCC 13.

Use `I(x)` to truncate a float toward zero and check that the integer fits in `I`. The `float_int` module also supplies two binary64 conversions to unsigned words. `f64_ceil_u64(x)` rounds toward positive infinity and `f64_trunc_u64(x)` rounds toward zero. Both zeros and values strictly between −1 and 0 yield zero. NaNs, infinities, values at or below −1 and values at or above 2⁶⁴ refuse with no result. Both procedures read the stored bits and require no foreign grant or specific host rounding mode. [Source](float_int.vive) · [Exact result proof](../../proofs/lean/ViveProofs/Arithmetic/Conversion/Unsigned.lean) · [Native checks](../tests/integration/ieee_bits/integer.py)

To choose a different range policy, use `TruncateFloatWord`. Supply the
raw bits in the format's width. Magnitudes below one give zero without
running the block. For larger magnitudes, the block sees the sign, the
unbiased exponent and the NaN flag. Reject or return another result for
nonfinite values and exponents above 63. The remaining values truncate
toward zero, with negative numbers encoded in two's complement.

<!-- vive:check -->
```vive
import std.float_int (TruncateFloatWord)

fn truncated<F:float>(x:F) -> value:word
  let negative exp:word, nan:bool
  bits := x.bits
  expand TruncateFloatWord F bits negative exp nan value
    guard !nan && exp < 8

pub fn narrow(x:f32):word => truncated(x)
pub fn wide(x:f64):word => truncated(x)
```

The same fragment works with a concrete format or a float parameter.
This example accepts magnitudes below 256 and returns negative integers
in a full word. A [second example](../tests/integration/ieee_bits/float_int_issuer.vive)
takes the exponent bound as an argument and stores the NaN flag in a word.
To check its emitted C worker and public export, run
`./vive coverage core/tests/integration/ieee_bits/float_int_issuer.vive truncated`.

Instantiate `ScaledIntegerToF32 encode` from `float_int` to convert a fixed-point value. `encode(raw, scale)` reads two signed 64-bit words in two’s complement and returns the binary32 encoding of `raw × 2^scale`. It rounds once to nearest, with ties to even. Overflow yields signed infinity. A subnormal result becomes signed zero after rounding. For example, `0xffffff × 2^-150` rounds up to the smallest normal, while `0xfffffe × 2^-150` becomes zero. A zero coefficient always gives positive zero.

Use `IntegralFloat` from `float_int` to round a raw encoding to an integral value in the same format.

<!-- vive:check -->
```vive
import std.float_int (IntegralFloat, IntegerRounding)

instantiate IntegralFloat round_bf16 bf16

pub fn ceil_bf16_bits(raw:word) -> result:word
  return round_bf16(raw, IntegerRounding::Upward)
```

Choose `f16`, `bf16`, `f32` or `f64`. The worker accepts word operands, ignores bits above the encoding width and returns the result in the low bits. It preserves the input sign on zero and preserves infinities. The optional `flush` flag replaces subnormals with signed zero before rounding. The optional `canonical` flag selects a positive quiet NaN with only the quiet bit set. Both flags are static and default to `false`, so the worker rounds subnormals and preserves each NaN encoding, including its sign and payload. Set only the last flag with `instantiate IntegralFloat canonical_bf16 bf16 false true`.

Use any of the four `IntegerRounding` directions or `IntegralRounding::NearestAway` to round ties away from zero. The worker refuses any other direction. It uses only integer operations. When the direction is already checked, `expand RoundIntegralBits precision fraction flush canonical bits direction value` lets a loop use that calculation directly. Set `precision fraction` to `16 10` for `f16`, `16 7` for `bf16`, `32 23` for `f32` or `64 52` for `f64`. [Source](float_int.vive) · [Native checks](../tests/integration/ieee_bits/integer.py)

When `bits` already encodes a finite whole number, write
`expand NarrowIntegral f64 bf16 bits result` to round it directly to bfloat16.
The source can be `f32` or `f64`. Use `f16`, `bf16`, `f32` or the
source format as the target. The result is a raw encoding. Rounding
uses nearest with ties to even, preserves signed zero and yields
signed infinity on overflow. Choose the [general half conversion](binary16.vive)
for values that may be fractional or nonfinite.

`expand RoundSignificand raw drop result` rounds a word to the nearest
multiple of `2^drop` and returns the high bits. Supply `drop` in
1 through 63. Ties go to the even integer. A carry past bit 63 wraps
to zero.

To round and clamp a floating-point value to a full integer type, name the two types. The library takes the width and signedness from the destination.

<!-- vive:check -->
```vive
import std.float_int (IntegerRounding, SaturatingCast)

instantiate SaturatingCast to_byte f32 i8

pub fn pixel(x:f32) -> channel:i8
  return to_byte(x, IntegerRounding::NearestEven)
```

In this example 2.5 gives 2 and 200 gives 127. The other directions are `TowardZero`, `Upward` and `Downward`. Each infinity gives the corresponding endpoint. NaN gives zero. Subnormal inputs participate in directed rounding. The calculation uses integer bits and leaves the floating-point environment alone.

For a width chosen at runtime, write `instantiate SaturatingInteger convert f32 word false false` and call `convert(bits, width, signed, direction)`. Pass 1 through 64 for `width` and 1 for signed or 0 for unsigned.

Use `word` as the carrier for widths through 64, or `u32` with a binary32 source for widths through 32. The worker sign-extends a signed result to the carrier width and returns a word with any higher bits zero. The first flag after the carrier chooses whether to flush subnormals to zero. The second maps NaNs to the positive endpoint when true and to zero when false.

To fix the destination, pass the width and signedness to `SaturatingField` before the two flags. This example converts binary32 to a signed byte, flushing subnormals and mapping NaNs to 127.

<!-- vive:check -->
```vive
import std.float_int (IntegerRounding, SaturatingField)

instantiate SaturatingField round_field f32 u32 8 1 true true

pub fn signed_byte(bits:word) -> result:word
  return round_field(bits, IntegerRounding::NearestEven)
```

To supply a rounding procedure, write `instantiate RoundedInteger store_rounded f32 word round_single true`. Then `store_rounded(raw, width, signed)` calls `round_single(raw)` once with its declared effects. It interprets the returned bits as binary32, truncates toward zero and clamps to the requested integer range. The last flag maps NaNs to the positive endpoint.

## Use the host floating-point environment

`ambient_f32_max_first` and `ambient_f64_max_first` select `b` when `a < b`. The corresponding `min_first` functions select `b` when `b < a`. Each returns `a` on ties (including opposite signed zeros) and unordered comparisons (either input is NaN). The comparison observes the caller's floating environment. For a numeric result when exactly one input is NaN, use the [checked number extrema](ieee_order.vive).

Use ambient arithmetic when a native caller observes the rounding mode, exception flags or subnormal controls. Both precisions support typed addition, subtraction, multiplication and division. Narrowing and widening casts observe the active environment. Existing exception flags stay set, and multiplying zero by infinity can trap when the host unmasks invalid operations. Grant the declaring module with `--trust-foreign-module` on export. [Binary32](ambient_f32.vive) · [Binary64](ambient_f64.vive) · [Executable host checks](../tests/integration/ambient_f32/check.py)

In a logical frame, `with ambient` applies these native operations to infix `+`, `-`, `*`, `/` and all six comparisons on concrete `f32` or `f64` values. Grant the file containing the block. Each operator lowers to a separate private leaf in source expression order. Compile with contraction disabled when separate rounding matters.

<!-- vive:check -->
```vive
pub fn lower_bound(x scale offset floor:f64) -> value:f64
  with ambient
    y := offset + scale * x
    if y < floor
      return floor
    return y
```

Nested control flow inherits the block's mode. Called procedures, including locally declared functions, use their own mode. Conversions, explicit `fp.*` instructions and integer operators keep their usual semantics. A reachable ordinary floating arithmetic operation can still require the default environment at the native entry.

| Conversion | Behavior |
| --- | --- |
| Checked signed truncation | Returns a sign-extended word. |
| `trunc_u32`, `trunc_u64` | Return a zero-extended 32-bit result or a full unsigned word. A fraction in (−1, 0) truncates to zero. Nonfinite inputs and out-of-range truncated integers refuse before writing or raising a floating exception. |
| `f32.lrint`, `f64.lrint`, `llrint` | Round to C `long` or `long long` and return a sign-extended word. On a target with 32-bit `long`, 2³² exceeds the `lrint` range and fits `llrint`. The native driver and math library determine out-of-range results, exceptions and errno. Within a formula, these functions follow its evaluation policy. |
| `ambient_f32_unit_scale` | Multiplies an unsigned factor up to 2,147,483,520 by a fraction in [0, 1], then truncates. These bounds keep the product within signed 32-bit range. |
| `ambient_f32_round_i32` | Rounds in the caller's rounding mode. Grant `ambient_f32.vive` for this operation and unit scaling. The compiler emits the operations inline under strict floating-point settings. |

## Choose a native formula

To match a C computation, use the same target, contraction options and math library. For example, `ambient fn mix = f64.expr x0 * x1 + x2 * x3` takes four binary64 inputs and produces one fresh binary64 result. Call it with `invoke mix dry sample wet history result ?`. Parentheses and ordinary precedence determine grouping. For a multiply-add with one rounding on every target, use `f64.fma`. Separate `f64.mul` and `f64.add` instructions round each result.

| Formula | Evaluation |
| --- | --- |
| `expr` | Compound expression under the native compiler's contraction setting |
| `call_expr` | Strict expression at a scalar function boundary using the target's `float` or `double` ABI |
| `native_expr` | Scalar function boundary under the compilation unit's floating-point options, including signed-zero and exception settings |
| `region_expr` | Allows evaluation within an eligible native loop. [Loop example](../tests/integration/ambient_region/energy.vive) |

Use `bits(0x3ff0000000000000)` for the exact binary64 encoding of 1. In `select(x0 >= bits(0), x0, -x0)`, the ordered comparison selects a single arm to evaluate. Unary and binary C math functions are available at the operand precision. For example, `f32.hypot` calls `hypotf`, and `f64.native_expr sin(x0)/sin(x1)` exposes both calls in one expression. For multiple NaN operands, the target may choose the resulting quiet NaN's sign and payload.

A conversion declares the input type. In `f64.native_expr from_u64(x0)`, a Core word crosses the function boundary as `uint64_t` and converts to binary64 under the driver's policy. A formula can mix `from_f32(x0)` with a binary64 `x1`, or use `from_i32`, `from_u32` or `from_i64`. The entry checks narrow integer limits. Each input has one type across all its occurrences.

For several outputs at one precision, use a group such as `ambient fn circle = f32.native_expr [sin(x0), cos(x0)]`. One private C helper evaluates the formulas in source order with the same typed inputs, allowing the compiler to combine related calls. The caller receives sine and cosine in separate fresh slots, in that order. [Mixed-input and grouped-result example](../tests/integration/ambient_groups/groups.vive)
