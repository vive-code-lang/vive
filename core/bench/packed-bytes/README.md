# Packed byte-string keys

`packed_from` copies a subrange of a borrowed byte view into an immutable `PackedBytes` key. The backing owner contains eight bytes per big-endian word, with at most seven padding bytes at the end. The record stores the byte length separately. Structural comparison reads the words first. At the first different byte the corresponding word compares in the same direction. If a longer key adds only zero bytes to a shorter one, the word count or byte length orders the shorter key first. Construction checks both bounds before allocating. A refusal returns the borrowed input and produces no key.

`packed_len`, `packed_get` and `packed_starts_with` take read-only references. The prefix client seeks to the prefix in a B-tree, borrows each resident key in order and stops at the first mismatch. This works for empty prefixes, zero trailers and prefixes ending in `0xff`. [Library](../../std/packed_bytes.vive) · [Prefix client](probe.vive)

Run from `core/` with the checked tools built and Lake on PATH.

```sh
CC=clang python3 bench/packed-bytes/check.py
CC=gcc python3 bench/packed-bytes/check.py --sanitize
```

The suite compares 4,785 construction, ordering, indexing and prefix-pair cases with Python byte strings and checks 769 ordered-map prefix scans against sorted keys. It runs the native host with both the detected and portable byte-order paths. Real allocator hooks record the exact requested sizes and exercise refusal at either construction. Sixty selected cases also run through the Lean reference and check the returned byte views. This suite records allocation requests and behavior. It does not measure byte-key throughput.
