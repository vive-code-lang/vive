# UTF-8 validation and owned strings

`utf8_validate` reads a shared byte view. It returns the number of valid bytes on success. On failure it returns the offset of the malformed scalar and the length that Rust reports through `Utf8Error::error_len`. Zero in that second output denotes an incomplete final scalar. Multibyte validation excludes overlong sequences, surrogate code points and values above U+10FFFF. [Validator](../../std/utf8_core.vive) · [String operations](../../std/utf8.vive) · [Scalar range proofs](Scalars.lean)

For views shorter than eight bytes, the [prefix scan](../../std/byte_scans.vive) skips ASCII bytes up to the first non-ASCII byte or the end. Longer views use the scan if the first eight bytes are ASCII. The scan can skip groups of 256 or 64 bytes, and its last word can overlap earlier ASCII bytes without reading past the view. On a longer mixed view, validation resumes at the start of the first eight-byte window containing a non-ASCII byte. An entirely ASCII view needs no further validation.

The [Reference reader](../../Vive/Core/Reference/Library/UTF8/Raw/Reader.lean) checks the selected procedure and its callees against an [independent scalar scan](../../Vive/Core/Reference/Library/UTF8/Scan.lean). For an empty or backed view whose length fits in a word, the proof covers both exits and preservation of the view and memory. The [authored library check](../../../proofs/lean/checks/Authored.lean) certifies every public procedure in `std.byte_scans` and checks `utf8_validate` separately. It reports the per-byte term of each bound on Reference instructions. Native timings require a separate measurement.

## Choose who owns the bytes

| Input and call | On success | On malformed input |
| --- | --- | --- |
| Shared bytes, `utf8_validate` | Return the valid byte count. | Return the valid prefix length and error length. |
| Shared bytes, [`utf8_from_bytes`](../utf8-borrow/README.md) | Return a validated view anchored to the caller’s descriptor. | Return the valid prefix length and error length. |
| Shared bytes, `utf8_string_from_bytes` | Copy into a new `Utf8String`. The source stays with the caller. | Refuse before allocating. Allocation refusal also leaves the result vacant. |
| Owned `ByteVector`, [`utf8_string_from_byte_vector`](../utf8-owned-bytes/README.md) | Transfer the buffer to the string. `utf8_string_into_bytes` transfers it back. | Return the original vector and the two error fields. |

An owned string stores its initialized octets in a [byte vector](../../std/byte_vector.vive). You can [edit the string](../utf8-mutate/README.md) or [borrow a view](../utf8-view/README.md). Closing the last live view permits an overlapping edit. The [text library guide](../../std/coverage/TEXT.md) covers searching, iteration, ASCII operations and UTF-16 conversion.

## Inspect one multibyte scalar

Build the [Core tools](../../README.md#try-it) and run the following from the repository root. The [example](../../spec/examples/utf8-owned-octets.vive) copies `xéy` into a string, selects the half-open byte interval `[1,3)`, and reads the two octets through a shared slice.

<!-- vive:run -->
```sh
cd core
.lake/build/bin/nativeC reference spec/examples/utf8-owned-octets.vive main
```

```json
{"status":"ok","result":50089}
```

The client combines the two bytes as `0xC3A9`, the UTF-8 encoding of `é`. For the model’s scalar range proofs, from `core/` run `lake env lean bench/utf8/Scalars.lean`. For individual operations, use the [view range replay](../utf8-view/README.md) or the [owned transfer replay](../utf8-owned-bytes/README.md).

From a built `core/` checkout, run the [Rust, native and Reference comparison](check.py) with Rust 1.88.0 and a C compiler that has address and undefined-behavior sanitizers. Set `RUSTC` and `CC` to select the compilers.

```sh
python3 bench/utf8/check.py . "$(mktemp -d)/utf8"
```

The checker and native exporter must both refuse a client that packs a `ByteVector` into the private `Utf8String` representation. The corpus includes boundary cases added after the following study.

## Original validation and timing study

The Rust 1.88 oracle and native client agreed on 1,362,076 inputs. The corpus includes every Unicode scalar, all byte pairs, invalid continuations, truncation, unaligned starts and 907,991 inputs abutting a protected page. The native client exercised 38,575 owned-string calls, including 1,636 allocation denials. The Reference interpreter agreed on 65 validation results and 490 owned-string outcomes. An external procedure that tried to pack unvalidated bytes into a string was rejected by the checker and the native exporter. The three Lean theorems establish the scalar ranges for accepted two-, three- and four-byte sequences. [Rust oracle](stock.rs) · [Native replay](native.c) · [Reference replay](../../tests/integration/ReferenceCases.lean)

With 65,536 ASCII bytes, validation used 59,451 instructions in Vive, 28,732 in Rust and 458,771 in a Clang++ client using ICU 74.2's `U8_NEXT`. For mixed UTF-8 the counts were 708,679, 704,559 and 532,499. Constructing, querying and copying out the mixed string took 893,151, 836,415 and 664,006. The Rust comparison validates the borrowed input before copying it into a new `String`. The table reports operation instruction counts for compiler `c6a2bfdc`. [All input shapes and alignments](results/instructions.tsv) · [Rust comparator](cost.rs) · [ICU comparator](cost.cpp)

The elapsed comparison repeated complete operations on 65,536 resident input bytes. Each owned call allocated and released a fresh string. Across two placements 32 bytes apart, paired median times for checked Vive and Rust were 3.11–3.51 µs and 1.84–2.74 µs for ASCII validation, 56.8–59.1 µs and 50.6–55.5 µs for mixed validation, and 15.6–15.7 µs and 5.04–5.89 µs for owned ASCII copy. Two-byte validation was slower than Rust in one placement and faster in the other. All 36 cells used eight accepted pairs on CPU 78 with sibling 79 idle. These clocks used the same `c6a2bfdc` compiler and native operation objects as the original instruction study. The separate `07792f6d` correctness replay reproduced all Rust and native corpus counts. [Paired elapsed results](results/elapsed.tsv)

[Original validation, instruction and elapsed comparison recipes](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/core/bench/utf8/README.md)

## Check the eight-byte validator

A complete eight-byte block must start and end on scalar boundaries.
The validator checks that each lead is in `C2..F4` and that all required
continuations are present. For wider encodings, the first continuation
selects one forbidden lead in each lane.

| Width | First continuation | Forbidden lead | Reason |
| --- | --- | --- | --- |
| 3 | `80..9F` | `E0` | Overlong encoding |
| 3 | `A0..BF` | `ED` | Surrogate |
| 4 | `80..8F` | `F0` | Overlong encoding |
| 4 | `90..BF` | `F4` | Beyond U+10FFFF |

Within each width, the low four bits distinguish the forbidden lead.
If the whole block cannot be accepted, the validator checks scalars in
order from the same position. It caps the length of each ASCII run at the
number of bytes left in the window so padding cannot count as input. It
retries a scalar crossing the window boundary at its lead and reports
truncation only at the end of the input.

Run `python3 bench/utf8/check_window.py` from Core with a built native exporter, Clang, `llvmlite` and `z3-solver`. It exports the actual private predicate through a temporary scalar wrapper, reads Clang's scalar LLVM instructions, and asks whether any 64-bit input differs from an independent UTF-8 grammar or reaches an invalid LLVM operation. The native corpus also runs the ordinary optimized build, exercises unaligned and protected boundaries, and checks the first error and ownership outcomes against Rust.
