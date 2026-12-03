# Numeric, byte and text primitives

Use `import std.bfloat16 as bf;` for [BF16 conversions](bfloat16.vive). They operate on the low 16 or 32 bits of a word, independently of the host floating-point environment.

| Word conversion | Little-endian row conversion | Result |
| --- | --- | --- |
| `bf.widen_bits` | `bf.widen_bits_row` | Exact binary32 encoding, preserving NaN sign, signaling bit and payload |
| `bf.widen_canonical` | `bf.widen_canonical_row` | Exact widening with every NaN mapped to `0x7fc00000` |
| `bf.narrow` | `bf.narrow_row` | Nearest BF16, ties to even, with every NaN mapped to `0x7fc0` |

Narrowing preserves signed zero, supports gradual underflow and rounds overflow to signed infinity. Row calls take an exclusive destination and disjoint source. They refuse incomplete elements or unequal element counts before writing. Run the [native check](../tests/integration/bfloat16/check.py) with `--exhaustive` to cover every binary32 encoding.

For packet parsing, open a cursor over the unread interval `[first, stop)` of a borrowed byte view. `byte_cursor_open` counts bytes. `bit_cursor_open_be` counts bits from the high end of each byte and `bit_cursor_open_le` counts from the low end. The cursor type fixes the unit and bit order at compile time. Its two offsets are tied to the exact input, so a caller can set a logical end inside the final byte. [Cursor library](cursor.vive)

Use `byte_cursor_peek` for a borrowed byte window or `bit_cursor_peek` for a word of up to 64 bits. `cursor_consume` advances by a checked width and the corresponding `read` combines a peek and an advance. Append `_back` to operate on the suffix, preserving the order of the field itself. A refused read preserves both offsets. To try several fields, `cursor_fork` the current interval, parse on the trial, then drop it to roll back or `cursor_commit` it to adopt its remaining interval. Commit requires that interval to fit inside the parent's current bounds and keeps both cursors on refusal. [Vorbis setup parser](../../ports/ffmpeg/vorbis/parser.vive) · [Two-ended reads and trial commit](../bench/bit-reader/cursor.vive)

[Byte I/O](byte_io.vive) reads and writes little-endian fields in borrowed buffers. The [bit reader](bit_reader.vive) reads unsigned and signed fields MSB first or counts a bounded unary prefix. Complete field and bounded unary reads advance the cursor only on success. For cumulative input, `bits_unary_continue` preserves progress across fragments and distinguishes an unterminated prefix from a violated bound. The unary scanner clips the search once by quota, cursor space and view length, then reads whole words between its partial head and tail. Typed words support `clz dst src` and `ctz dst src` to count zeros from either end. Both return 64 for zero. The FLAC decoder uses these ordinary library procedures for STREAMINFO, frame headers and Rice-coded residuals. [Fragment and bound checks](../bench/bit-reader/check.py) · [Executable cursor and framing cases](../../ports/ffmpeg/flac_framing_check.py)

`bits_read_le` reads up to 64 bits least-significant-bit first. `bits_ones_le` counts a run of ones through its terminating zero. Both leave the cursor unchanged when the input or bound is insufficient. `crc32_ieee_update` accepts the preceding reflected CRC state, so callers can checksum a stream across multiple borrowed buffers. For callers that maintain their own scan loop, `crc32_ieee_step8` advances a word by eight reflected shifts with polynomial `0xedb88320`. This also defines its result for inputs greater than 255. For the unreflected IEEE polynomial, `crc32_ieee_msb_entry` returns the table contribution of the low eight bits. Ogg and FFV1 combine that contribution with the previous register shifted left by eight. [Bit reader](bit_reader_le.vive) · [CRC32](crc32.vive) · [Eight reflected shifts](crc32_step.vive) · [Guarded reads and split checksums](../bench/bit-reader/check_le.py)

Packed byte-string keys store eight bytes per word. Their structural order matches lexicographic byte order, including proper prefixes with zero trailers. Construction accepts a borrowed byte subrange. Indexing and prefix checks can inspect a resident key through a scoped reference. [API and prefix scans](../bench/packed-bytes/README.md)

`word_shift_left_exact(data, count, result)` returns the exact unsigned left shift
or refuses without publishing a result. Counts of 64 or more refuse even for
zero data. The caller can apply its own domain limits after success.
[Core procedure](checked_word.vive)

`word_round_mask` computes `(value + mask) & ~mask` for two unsigned words and refuses sums above `UINT64_MAX`. An alignment of 5 uses mask 4, so input 7 produces 11. Both FFmpeg’s sample and frame layouts use this mask rule. [Source](word_align.vive) · [128-bit reference](../bench/word-align/check.c)

`i64_to_f64` interprets all 64 bits of a word as a two’s-complement integer and returns the nearest binary64 value, with ties going to the even significand. Integer zero produces +0. Modular subtraction gives the exact magnitude even for `INT64_MIN`. A caller with a narrower signed input first sign-extends it to 64 bits. Native calls use the existing IEEE export and floating-point environment requirements. [Source](int_float.vive) · [Bit-exact checks](../bench/ieee/signed64/check.py) · [IEEE execution profile](../design/ieee/README.md)

Use the ambient arithmetic modules when a native caller observes its rounding mode, exception flags or subnormal controls. Both precisions support add, subtract, multiply and divide. The operations accept typed floats. The narrowing and widening casts observe the active floating-point environment. A checked signed truncation returns a sign-extended word. `trunc_u32` returns a zero-extended 32-bit unsigned result, and `trunc_u64` returns the full unsigned word. A negative fraction greater than −1 truncates to zero. Both conversions reject nonfinite inputs and integers outside the result range before changing the output or raising a floating exception. Existing exception flags stay set. If the host unmasks invalid operations, multiplying zero by infinity can trap. [Binary32](ambient_f32.vive) · [Binary64](ambient_f64.vive)

`f32.lrint` and `f64.lrint` round to C `long` and return a sign-extended word. Use `llrint` for C `long long`. The native driver and math library determine the result, exceptions and errno for out-of-range inputs. On a 32-bit-long target, 2^32 fits `llrint` but falls outside `lrint`’s range. Within a formula, `lrint(x0)` and `llrint(x0)` produce integers under the formula’s declared evaluation policy.

A compound expression can follow the native compiler's contraction setting. For example, `private ambient mix f64.expr x0 * x1 + x2 * x3` takes four binary64 inputs and one fresh binary64 result. Write `invoke mix dry sample wet history result ?` inside a procedure and grant the module declaring `mix` when exporting it. Parentheses and ordinary arithmetic precedence determine evaluation. Compile the generated unit with the same target and contraction options as its C counterpart. Use `f64.fma` when one rounding of a multiply-add is required on every target. Separate `f64.mul` and `f64.add` instructions each round their own result.

Use `bits(0x3ff0000000000000)` for an exact binary64 constant. `select(x0 >= bits(0), x0, -x0)` evaluates one arm of an ordered comparison. Unary and binary C math functions that take and return the same precision are available directly. For example, `f32.hypot` calls the platform’s `hypotf`, and `f64.native_expr sin(x0)/sin(x1)` gives the compiler both calls in one expression. Link the same math library as the application.

Use `call_expr` when a strict expression must run at a native scalar function boundary. Its parameters and return use the target’s `float` or `double` ABI. Use `native_expr` for the same boundary under the compilation unit’s own floating-point options, including its signed-zero and exception settings. `region_expr` also permits the optimizer to evaluate the formula within an eligible native loop. For numerical operations with multiple NaN inputs, the target may choose the sign and payload of the resulting quiet NaN.

An explicit conversion inside a formula declares the original type of that input. For example, `f64.native_expr from_u64(x0)` receives a Core word, passes a `uint64_t` to the native function and converts it to binary64 using the driver's policy. A formula can combine `from_f32(x0)` with an ordinary binary64 `x1`, or use `from_i32`, `from_u32` or `from_i64` for a signed or unsigned integer. Narrow integer input limits are checked at entry. Repeated occurrences of an input have one source type.

A `native_expr` can return several results at the same precision. For example,
`private ambient circle f32.native_expr [sin(x0), cos(x0)]` publishes the sine
first and the cosine second. All formulas share the same typed inputs. The C
backend evaluates the formulas in source order in one private helper, allowing
the platform compiler to combine related library calls. The ordinary checked
caller receives each result in its own fresh slot. [Mixed-input and grouped-result example](../tests/integration/ambient_groups/groups.vive)

Use `ambient_f32_unit_scale` to multiply a factor up to 2,147,483,520 by a fraction from zero through one and truncate the result. The input bounds establish that the signed result fits. `ambient_f32_round_i32` rounds to an integer in the caller’s rounding mode. Grant `ambient_f32.vive` with `--trust-foreign-module` when exporting these instructions. The native compiler emits the operations inline under strict floating-point settings. Existing builds can remove `-include core/runtime/ambient_f32.h`.

Open a [byte plane](byte_plane.vive) with `byte_plane(data, origin, pitch, width, rows)` or `byte_plane_mut` for writes. Row zero begins at `origin`, and `pitch` is the signed displacement in bytes between successive rows. Construction checks the first and last row against the exact borrowed descriptor. Every intervening row lies between them. Reversed, repeated and overlapping rows are valid. `byte_plane_row` or `byte_plane_row_mut` lends a row of exactly `width` bytes. An exclusive row suspends access through its parent until the row's last use. [Signed row copy](strided_copy.vive) · [ProRes pixel writer](../../ports/ffmpeg/prores/dsp/pixels.vive)

Use `byte_plane_padded` or `byte_plane_mut_padded` with an additional `readable` width after `width` to describe trailing padding on every row. Construction requires `width ≤ readable` and checks the full readable footprint, including the final row. `byte_plane_readable` and `byte_plane_mut_readable` lend the padded bytes read-only. A zero-height plane has no rows. A zero readable width yields an empty view at every valid row index. [Reference and native cases](tests/storage/check.py)

`byte_rows_envelope` computes the minimal backing span and row-zero offset when only the dimensions and signed pitch are known. It refuses a span larger than a word. `byte_rows_within` tests whether every row lies in one allocation. It accepts an offset, capacity, row width, count and signed byte stride. Zero rows or zero width touch no bytes. For three five-byte rows beginning at byte 16 with stride −8, a 21-byte allocation suffices, and 20 bytes do not. [Source](strided_range.vive) · [Signed 128-bit reference](../bench/strided-range/check.c)

`byte_rows_relation` classifies two increasing row grids as separate, interleaved without overlap, or overlapping. It refuses a nonempty grid whose pitch or last endpoint is invalid. [Source](strided_disjoint.vive) · [Independent row-grid comparison](../bench/strided-range/disjoint.c)

`byte_rows_readable` checks signed-pitch rows in a prefix and an optional suffix separated by a gap. `byte_copy_rows` checks every source row and the destination capacity before copying into a contiguous output. It uses the `byte_copy_bulk` identity map for individual row fragments. An empty copy returns zero, and a refused copy leaves the destination bytes intact. [Row copy](strided_copy.vive) · [Identity map](byte_copy.vive) · [Independent row-layout comparison](../bench/strided-range/copy.c)

`byte_find` returns the first matching byte at or after a start offset, or the input length when no match exists. `byte_trim_end` returns the prefix length after removing a suffix of equal bytes. It checks the final byte first and scans longer runs eight bytes at a time. Both operate on borrowed byte views. [Source](byte_search.vive) · [Reference cases](../bench/byte-search/Reference.lean) · [Guarded find comparison](../bench/byte-search/host.c)

The word-level matching mask and first/last matching lane live in [word_byte_lanes.vive](word_byte_lanes.vive), shared by byte-view and typed word-window searches.

[Borrowed byte comparison](byte_order.vive) returns 0, 1 or 2 for less, equal or greater in unsigned lexicographic order. It compares complete eight-byte groups as big-endian words, then reads the tail one byte at a time. A proper prefix sorts before the longer input. The procedure allocates no storage. [Proofs and executable checks](../bench/byte-order/README.md)

`bits_reverse8` and `bits_reverse16` reverse the low octet or halfword of a word. The octet procedure has a checked 256-entry table for byte inputs. [Bit reversal](bit_reverse.vive)

`bits_count_ones` returns the number of set bits in a 64-bit word. [Bit count](bit_count.vive)

`ascii_uint` consumes a decimal field, clamps its value to the caller's limit and reports overflow. `ascii_uint_exact` refuses at the first overflowing digit. Both leave their outputs vacant if no digit was read. [ASCII scanners](ascii.vive)


`ascii_decimal` reads one complete unsigned decimal field up to a caller-supplied limit. `hex_decode` accepts either letter case and reports how many bytes it wrote. `word_gcd` and `word_fraction` operate on unsigned 64-bit words. A zero denominator refuses the fraction. [ASCII](ascii.vive) · [Hex](hex.vive) · [Rational arithmetic](rational.vive)
