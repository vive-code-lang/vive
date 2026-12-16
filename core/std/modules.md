# Select a standard module

Use the same import in a source file, a package and the installed Python wheel. The dotted `std` name selects the installed library. To use your own file, import its quoted path.

<!-- vive:check -->
```vive
import std.be as wire (Width)

pub fn prefix(src:bytes, n:word):word
  width := Width(n)?
  return wire.read(src, width)?
```

In a package, add the module to `vive.toml`.

```toml
[dependencies]
std = { modules = ["be"] }
```

Only `Width` is available by its short name here. `wire` selects the other public names. The package includes the module's dependencies automatically. To see a declaration and its exit roles, use `./vive signature std.be --entry write`. In an installed wheel, use `vive` in place of `./vive`.

Standard modules also select their dependencies by dotted name.
For example, [`std.crc32`](crc32.vive) imports
[`std.crc32_portable`](crc32_portable.vive), which imports
[`std.crc32_step`](crc32_step.vive). Moving the project or installation
keeps these logical paths in the captured source graph.

## Bytes and words

| Import | Operations |
|---|---|
| [`std.be`](be.vive), [`std.le`](le.vive) | Read or write a field at the start of a byte view. Both use the same [`Width` and `WriteError`](byte_width.vive). |
| [`std.bytes`](bytes.vive) | `reverse(data)` returns the size. `fill(data, first, count, value)` writes one checked range. `compare(a, b)` returns 0, 1 or 2 for less, equal or greater. |
| [`std.bit_writer`](bit_writer.vive), [`std.bit_copy`](bit_copy.vive), [`std.bit_packer`](bit_packer.vive) | [Write bit fields](primitives.md#write-bit-fields) most significant bit first or pack little-endian words. |
| [`std.words`](words.vive) | `total(data)`, `count(data, key)` and `find(data, key)` scan an unsorted span. Total refuses on overflow. Find returns `Some(index)` for the first match or `None`. |
| [`std.search`](search.vive) | On a readonly sorted span, `lower_bound` and `upper_bound` delimit the equal keys. `binary_search` returns the insertion index on refusal. |
| [`std.utf8`](utf8.vive) | `utf8_validate` reports the valid prefix and the invalid sequence width, zero for an incomplete suffix. |

Run `./vive coverage core/std/byte_width.vive write_be` to check the
[byte order, field width and refusal paths](../Vive/Core/Reference/Library/Endian/Reader.lean).
For a width from 1 through 8 and a stored byte view, a short view takes
priority over overflow. Either refusal preserves all memory. A successful
write leaves the suffix untouched.

A caller can accept a word count and publish a tag and payload.
Run `./vive coverage surface/tests/stdlib/wire.vive write_big` to
check all widths. The conversion `Width(count)?` refuses outside
1 through 8 before any byte edit or result publication. For an
admitted width, tag 0 carries the number of bytes written. Tag 1
carries 0 for a short view or 1 for overflow.

The [byte reader examples](../tests/integration/tooling/byte_readers.vive)
return a named field result, a UTF-8 verdict, a Boolean and a comparison
code. Run `./vive coverage core/tests/integration/tooling/byte_readers.vive scan`
to see the reference instruction bound. The proof follows the selected
worker and checks both exits. A caller that drops the UTF-8 error step
loses that guarantee.

In the same file, `fill` and `reverse` edit an entire byte view one
element at a time. The [loop proof](../Vive/Core/Reference/Library/Bytes/Edit/Kernel.lean)
tracks the edited prefix or both ends and preserves memory outside
the view. On an odd reversal the middle byte stays put.

For `field` and `fill`, the
[Reference host entry](../../proofs/lean/ViveProofs/HostEntry.lean)
rejects a width outside 1 through 8 or an octet above 255 before
calling the worker. `HostEntry.rejects` proves this for public inputs.
The worker proofs assume the declared ranges. The `fill_word` worker
accepts a full word and itself refuses values above 255 before
accessing the bytes.

Run `./vive coverage core/std/bytes.vive reverse` for the SDK
implementation. It reverses pairs of eight-byte words, then finishes
with single bytes. If the words overlap near the middle, both stores
write the same reflected byte because both loads came first. The
[proof](../Vive/Core/Reference/Library/Bytes/Edit/Chunks.lean)
uses the same invariant across both loops. The `flip` example returns
the length from a single reversal. The `restored` example reverses
twice and leaves the original order intact, so the report omits the
reversal claim.

The SDK’s `std.bytes.fill` takes a mutable view, a first index,
a byte count and a value. It refuses values above 255 and ranges
extending beyond the view, including a zero-length range that starts
past the end. Each refusal leaves memory unchanged. A successful call
preserves the parent descriptor and every byte outside the range.
Run `./vive coverage core/std/bytes.vive fill` to see
the [window proof](../Vive/Core/Reference/Library/Bytes/Fill/Reader.lean)
and the bound in terms of the requested count. The typed `paint`
example forwards that result. Swapping the start and count or swallowing
the refusal loses the guarantee.

Use `min(a, b)`, `max(a, b)`, `a == b`, `a < b` and `x in low..=high` directly.

Pass a subspan as `words.total(data[first..last])?`. The interval includes
`first` and excludes `last`. Reversed or out-of-bounds endpoints refuse.

Run `./vive coverage core/std/words.vive find` to see the reference proof
and step bound. For a span of fewer than 2^64 words, `Some(i)` carries
the first matching index relative to that span. A miss succeeds with
`None`. The [caller](../../surface/tests/stdlib/words/policy.vive)
returns the same answer as `(1, i)` or `(0, 0)`. Select `count` or
`total` to inspect the corresponding proof, including overflow refusal.

To keep validated UTF-8 text, construct an owner from the byte view.
Queries borrow the owner. Here `using` releases it when the function exits.

<!-- vive:check -->
```vive
import std.utf8 (utf8_string_from_bytes, utf8_string_len)

pub fn length(input:bytes):word
  using text := utf8_string_from_bytes(input)?
  return utf8_string_len(&text)?
```

Use `utf8_string_write(&text, dst, offset)?` to copy the encoded bytes into
`dst:mutbytes`. [Byte vectors](byte_vector.vive) and
[packed keys](packed_bytes.vive) use `byte_vector_write(&vec, dst, offset)?`
and `packed_write(&key, dst, offset)?` respectively. Each checks the whole
destination range before writing and keeps the owner available.

To iterate, keep the same named reference alive for the view and cursor.
Only `chars` advances. The string, view and yielded scalar are read-only.
This function returns 233 for `hex:c3a9`. Empty or malformed input fails.

<!-- vive:check -->
```vive
import std.utf8 (utf8_string_from_bytes)
import std.utf8_view (utf8_as_str, utf8_str_chars, utf8_chars_next)
import std.utf8_scalar (utf8_scalar_value)

pub fn first_scalar(data:bytes):word
  using text := utf8_string_from_bytes(data)?
  using root := &text
  using view := utf8_as_str(root)?
  using chars := utf8_str_chars(root, view)?
  using scalar := utf8_chars_next(root, edit chars)?
  return utf8_scalar_value(scalar)?
```

For a fixed wire layout, use a byte access such as `src.u32be[@offset]`. For a runtime width, `Width(n)?` admits 1 through 8 bytes. A short read refuses. A write returns the width on success. On refusal it returns `Short` or `Overflow` and leaves the destination unchanged. Length is checked first. Pass a subview for an offset.

The [scalar client](tests/scalars/lib.vive) writes a little-endian field, checks it by reading it back and leaves the fourth byte untouched.

<!-- vive:run -->
```sh
./vive run core/std/tests/scalars/lib.vive encode_little hex:aabbccdd 3 74565
```

```json
{"status":"ok","result":3,"mutableBytes":[[69,35,1,221]]}
```

## Owning collections

[`std.vector`](vector.vive), [`std.deque`](deque.vive), [`std.map`](map.vive) and [`std.set`](set.vive) export generic collections and short names for the checked workers. A word collection specializes the same operation as a collection of records. Each operation keeps its original input modes, returned loans and ownership on refusal. Query the operation you need, for example `./vive signature std.vector --entry push`.

The [queue client](tests/queues/lib.vive) pops a vector, moves the value into a deque and reads it from the front. Both owners are released when their scopes end.

```sh
./vive test core/std/tests/queues
```

See the [library index](README.md) for other algorithms, providers and host adapters.
