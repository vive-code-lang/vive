# Formatting and serialization

Use `format` to produce decimal text, `json` to encode or decode a UTF-8 string token, and `serialization` to put a length before arbitrary bytes. All three are checked libraries and require no native grant. In a package, keep the examples’ imports and select the modules you need in `vive.toml`. [Package guide](../design/packages.md)

```toml
[dependencies]
std = { modules = ["format", "json", "serialization"] }
```

## Formatting words

`format_decimal value → data` formats an unsigned 64-bit word. `format_signed value → data` interprets those bits as a signed 64-bit integer. For example, the all-ones word produces `18446744073709551615` or `-1`, respectively. Both return the shortest decimal representation in an owned `buffer<u8>` without a terminator. Drop the buffer after use, including if a later copy refuses. [Formatting source](format.vive) · [Caller with cleanup on both exits](../tests/integration/packages/codecs/lib.vive)

For existing storage, `ascii_decimal_width value → digits` gives the number of bytes to reserve for an unsigned value, including one byte for zero. `ascii_write_decimal dst at value → end` writes digits from right to left and returns the position after the last digit. For input, `ascii_decimal src limit → value` accepts a complete unsigned decimal field up to and including `limit`. It refuses an empty field, a sign, trailing characters or overflow. [Decimal parser](ascii.vive) · [Digit writers](ascii_digits.vive)

For writing alone, select `ascii_digits`. Both `ascii` and `format` expose
the digit writers and decimal parser. Use `ascii_decimal_suffix` or `ascii_hex_suffix` to fill the end of a byte view in one pass. Each writes the shortest unsigned representation and returns the first occupied position. Hex letters are lowercase. Zero writes one digit. Neither writer adds a sign, prefix or terminator.

<!-- vive:check -->
```vive
import std.ascii_digits (ascii_hex_suffix)

pub fn write_id(dst:mutbytes, value:word) -> start:word
  return ascii_hex_suffix(dst, value)
```

For 255 and a five-byte view, `start` is 3 and the final two bytes are `ff`. The first three keep their previous values. A short view retains the least significant digits that fit and the call refuses. A 20-byte view fits every decimal word and a 16-byte view fits every hexadecimal word.

## Append numbers to a message

This message owns a byte buffer. Define how it accepts bytes, then
instantiate [`FormatNumbers`](format_numbers.vive) in the same namespace.

<!-- vive:check -->
```vive
import std.format_numbers (FormatNumbers)
import std.owned_vector (vector_extend_bytes)

pub record Message data:buffer<u8>
namespace Message
  pub fn append(edit dst:Message, part:bytes)
    vector_extend_bytes(edit dst.data, part)
  instantiate FormatNumbers Message

  pub fn reading(edit dst:Message, id:word, value:i64)
    dst.hex(id)
    dst.append("=")
    dst.signed(value)
```

With ID 31 and value −9, `reading` appends `1f=-9`. Use `decimal` for an
unsigned word. `hex` also takes a word. `signed` takes an `i64` and works
for its minimum value. Each call formats the digits in an inline array
and lends their bytes to `append` once. For a negative number, `signed`
first appends the minus sign. No method adds a terminator.

The sink decides how to write each part. Here the buffer grows only when
it needs room for the next part. If a call refuses, earlier parts remain,
including a minus sign already written. A [bounded writer](../tests/integration/packages/codecs/lib.vive)
uses the same family and can retain part of a digit sequence. It needs
only `format_numbers`.

## JSON strings

Positions and lengths count bytes. Use `json_quoted_len` when allocating a
destination. [Quoting and unquoting](json.vive) write through a borrowed
`dst:mutbytes` descriptor. Call `json_quote(src, dst, at)` to append a
token at a byte offset. Use the returned position for the next write.

| Operation | Success | Refusal |
| --- | --- | --- |
| `json_quoted_len src → size` | Counts the escaped representation including both quotation marks. | Malformed UTF-8 or length overflow. |
| `json_quote src dst at → next` | Writes the token at `at`, escaping quotation marks, backslashes and control bytes. Returns the position after the closing quote. | Checks UTF-8 and available room before writing. |
| `json_unquote src at dst → next size` | Reads one token at `at`. Decodes short escapes, UTF-16 surrogate pairs and literal UTF-8 into the first `size` bytes of `dst`. | Malformed escapes, unpaired surrogates, invalid UTF-8 or insufficient space can leave a partial result in `dst`. |

For the input bytes `"a\n"` starting at offset 0, decoding returns `next = 5` and `size = 2`. The output is `a` followed by a newline. To require exactly one token in the input, check `next == src.len`. When parsing a larger message, resume at `next`.

## Binary frames

A frame contains the payload length as canonical unsigned LEB128 followed by exactly that many bytes. Each length byte carries seven bits, least significant group first. Its high bit marks another group. An empty payload encodes as `00`. A 128-byte payload starts with `80 01`. [Frame source](serialization.vive) · [Integer codec](leb128.vive)

| Operation | Result |
| --- | --- |
| `next := frame_write(src, dst, at)` | Borrows `dst:mutbytes` and checks space for the length and entire payload before writing. Returns the first byte position after the frame. |
| `frame_read src at → first count next` | Validates the length and presence of all payload bytes. Borrow the original payload as `src[first,count]`, then resume at `next`. |
| `uleb64_prefix(src, offset, bounded=1, minimal=1) → next value ! issue` | Reads an unsigned prefix with optional bounds and precise refusal codes. |
| `uleb64_read src at → next value` | Reads one canonical unsigned word. Truncated, redundant and overflowing encodings refuse. |
| `uleb64_write dst at value → next`, `uleb32_write dst at value → next` | Write a number directly. A short destination can retain an encoded prefix. The 32-bit writer checks its value range first. |

For example, `02 68 69 00` contains the bytes of `hi` followed by an empty frame. Reading at 0 returns `first = 1`, `count = 2`, `next = 3`. Reading at 3 returns `first = 4`, `count = 0`, `next = 4`. Both reads use the same input storage.

Use the read-only `leb128_read` module when scanning a byte stream.
`leb128` also exports `uleb64_prefix`. The defaults require a minimal
encoding that fits in 64 bits. Each flag defaults independently. For
example, `next value = uleb64_prefix(src, at, minimal: 0)` accepts
redundant groups and keeps the 64-bit bound. The reader stops at the first byte with
its high bit clear and returns the position just after it. On refusal,
`issue` identifies the first problem. [Reader source](leb128_read.vive)

* `UlebFault::Short` means the input ended before a terminator.
* `UlebFault::Invalid` means the tenth byte continues, or its payload
  exceeds one bit in bounded mode. With `bounded=0`, a terminating
  tenth byte contributes its low bit and the higher payload bits are
  truncated.
* `UlebFault::Noncanonical` means a multibyte encoding ends in a zero
  group. With `minimal=0`, the reader accepts that group.

When expanding a single group, supply the fault destination after the
diagnostic flag. The [canonical reader](leb128.vive) uses
`expand UlebGroup src at acc shift 0 _`. The [prefix reader](leb128_read.vive)
uses `1 issue bounded minimal` after `shift` to record the fault in `issue`.
Both run the supplied block when the group terminates the encoding.

## Call the codecs from a host

The [example manifest](../tests/integration/packages/codecs/vive.toml) exports decimal, JSON, frame and integer functions. With the package tools built, run this command from the repository root to generate a static library and its C declarations.

```sh
./vive build core/tests/integration/packages/codecs --kind static -o /tmp/libcodecs.a --header /tmp/codecs.h
```

The `codecs` function in the [native integration test](../tests/integration/packages/native_applications.py) shows the corresponding calls through Python's `ctypes`. It compares decimal output against Python integers and JSON string round trips against Python's JSON library, and checks frame boundaries, truncated payloads and malformed LEB128 input.
