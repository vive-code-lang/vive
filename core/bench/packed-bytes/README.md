# Packed byte-string keys

Use `using key := packed_from(src, start, n)?` to own a copy of a byte window. Construction checks the start and length before allocating and keeps the input view on either exit. If a table already owns the key and you only need to search it, use a [borrowed window lookup](../packed-lookup/README.md). [PackedBytes implementation](../../std/packed_bytes.vive)

Each word stores eight bytes in big-endian order. The final word is padded with zeros and the record carries the exact byte length. For example, the keys `[0x61]` and `[0x61, 0x00]` have the same packed word. Comparing their lengths keeps the shorter key first. When two byte strings differ within a word, comparing their big-endian words gives the order of the first different byte.

`packed_len(&key)?`, `packed_get(&key, index)?` and `packed_starts_with(&key, &prefix)?` borrow their inputs. The [prefix client](probe.vive) seeks to the prefix in a B-tree, borrows each resident key in order and stops at the first mismatch. This also handles an empty prefix, zero trailers and a prefix ending in `0xff`.

All public offsets and counts use bytes. `packed_copy_range(edit row, &key, dst, start, n)?` copies between two packed strings, retaining the other bytes of `row`. `packed_write(&row, out, dst)?` writes the full string to a mutable byte view. Each operation checks both ranges before its first store. Use `packed_grow(edit row, size)?` first to extend a short destination with zero bytes.

See [Check packed bytes](../../std/map.md#check-packed-bytes) for typed callers and the Reference guarantees for these operations.

## Check construction and scans

Run the [driver](check.py) from `core/` with the [pinned toolchain](../../lean-toolchain), Python 3 and GCC with sanitizer support.

```sh
lake build vive nativeC
CC=gcc python3 bench/packed-bytes/check.py --sanitize
CC=gcc python3 bench/packed-bytes/check_write.py --sanitize
```

The scan driver compares byte pairs against Python byte strings and B-tree prefix scans against sorted keys. It runs both native byte-order implementations and selected Lean reference cases. Allocator hooks check requested sizes and exercise refusal during either key construction. The [write driver](check_write.py) checks complete writes, partial range edits and ASCII scans against a byte array at every word alignment.

## Native controls

The pair workload constructs two independent keys from a borrowed input, compares them, checks both prefix directions and folds every byte. The index workload parses a length-prefixed stream into an ordered map and seeks to a prefix. It visits up to 64 matches in the middle group or all keys with the common leading byte, folds the full key and insertion value, then drops the map. [Vive workloads](probe.vive) · [Rust](controls.rs) · [C++](controls.cpp)

Each arm receives the same prepared input, with 7–10 or 23–26 bytes per key in sorted or permuted order. Timing and allocation counts cover owned-key construction, the pair or map operations and destruction. Preparation and disposal of the input buffer happen outside that interval. The Python oracle reconstructs the input independently and checks the full result. [Fixture](fixture.c) · [Recorded measurements](RESULTS.md)

From `core/`, run the following on Linux with Clang, clang++ and Rust to check the digests and allocation counts. For timing, append `--cpu "$CPU"` with the logical CPU assigned to the run. [Measurement driver](measure.py)

```sh
CC=clang CXX=clang++ RUSTC=rustc python3 bench/packed-bytes/measure.py \
  --out /tmp/vive-packed-bytes --source-revision "$(git rev-parse HEAD)"
```
