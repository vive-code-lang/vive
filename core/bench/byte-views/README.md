# Borrowed byte views

A `bytes` argument can read an external byte buffer. A `mutbytes` argument can also write it. Both have fixed length, own no memory, and must stay live on both normal procedure exits. A procedure can forward a view to another procedure, but it cannot move or drop it, return a new one, or keep one in a record or collection. A caller can pass either view to a `bytes` parameter. Several readers can share the same writable buffer during one call. A `mutbytes` parameter requires exclusive use of its argument. The caller regains its original access on return.

The [call proof](../../Vive/Values/ByteCalls.lean) shows that every byte formal in an accepted concrete argument list inherits a loan from its caller. The loans in the callee stay pairwise compatible when the caller supplies correctly typed, compatible views. The result covers arbitrary argument order, including non-byte parameters.

| Core instruction | Effect |
|---|---|
| `bytes.len n view` | Writes the length in bytes to a word slot. |
| `bytes.load n view index else bad` | Reads one unsigned byte as a word. An out-of-bounds index takes `bad` and leaves `n` unchanged. |
| `bytes.read n view offset layout else bad` | Reads one unsigned element at a byte offset. The layout is `u8` or an explicit `u16`, `u24`, `u32`, `u48`, or `u64` endian layout such as `u48be`. A short view or out-of-range offset takes `bad` and leaves `n` unchanged. Unaligned reads are valid on both read-only and writable views. |
| `bytes.write view offset layout n else bad` | Writes a word in the chosen unsigned byte layout. The whole field must fit the view without wrapping, and the word must fit the field. Either failure takes `bad` before any byte changes. Accepts only `mutbytes`; offsets need no alignment. |
| `bytes.store view index n else bad` | Writes through `mutbytes`. An out-of-bounds index or a value above 255 takes `bad` and leaves the buffer unchanged. |

Earlier successful writes remain visible after a later refusal or fault. A failed export leaves its scalar result untouched. Host views may be empty; the C ABI uses a pointer and a `size_t` length for each input. Read-only ranges may overlap. A writable range cannot overlap another view, and the scalar output must not overlap any nonempty view.

The C caller must supply live objects with at least the stated length and an aligned, writable result word for the duration of the call. The wrapper can check address arithmetic and overlap, but it cannot establish allocation size or lifetime.

`runHostObserved` accepts word, `bytes`, and `mutbytes` inputs and returns a `RunReport` and the final buffers in byte-input order. Each host input describes its own logical region in the reference model. The native wrapper checks overlap between physical addresses supplied by C callers. Existing `span` arguments remain read-only views over owned **words**, with word-relative bounds; they are a distinct type.

From `core/`, run `python3 bench/byte-views/check.py` for the reference tests, source capability rejections, and native host ABI checks. Pass `--sanitize` to enable ASan/UBSan for the native tests. The reference tests also cover `shl`: as with `shr`, the word shift count is masked to the low six bits.

Run `python3 bench/byte-views/packed-write.py --sanitize` from `core/` to compare exact-width stores against Python byte encoding, the Lean interpreter and both native and portable C byte-order paths.

The host overlap check compares the second range’s last-byte offset with the combined width of the two ranges. An empty range has no overlap. If the combined width overflows, any two valid ranges of those lengths overlap. The Lean proof covers the full result and argument checks, including a pair visited before its second argument’s extent is checked. The C fixture compares high addresses, extreme sizes, adjacency, and ordinary random inputs with a 128-bit arithmetic oracle. [Admission proof](../../Vive/Values/ByteRanges.lean) · [Oracle](ranges.c)

From `core/`, run `cc -O3 -std=c11 -Iruntime bench/byte-views/ranges.c -o /tmp/vive-range-oracle && /tmp/vive-range-oracle`.
