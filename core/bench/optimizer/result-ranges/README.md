# Contiguous result words at a checked native entry

A borrowed export with at least three word results and exactly one view can admit
consecutive output words as a single writable range. The wrapper tests both
address orders. If the addresses match and the whole range is valid, it checks
each input view against that range once. The ordinary checks handle any other
layout, including a run that wraps at the address-space boundary. All checks
finish before the procedure starts.

`ResultRun.matched` relates the address tests to the caller's original argument
order. `ResultRun.checks_iff` proves equivalence to the ordinary output and
view checks, including empty views, overlapping reads and exclusive writes.
The code generator selects the grouped check for Clang speed builds on 64-bit
x86. GCC 13 took longer on scattered RF64 outputs with the same check. A
two-view point resampler also regressed on scattered outputs for short blocks.
Both retain individual checks. Size-optimized and unoptimized builds retain
them as well.

On a Xeon Platinum 8573C, the public RF64 `wav_ds64` entry consumed the
same finite headers and returned the same four words in matched Vive, C++20
and Rust implementations. Each cell reports median nanoseconds per call,
including admission. The C and C++ toolchains were Clang 18.1.3 and the Rust
toolchain was 1.97.1, all at `-O3` or Rust's equivalent on x86-64-v3.

| Caller output order | Parent Vive | Grouped Vive | C++ | Rust |
|---|---:|---:|---:|---:|
| Ascending | 9.58 | 7.13 | 8.99 | 10.98 |
| Descending | 9.57 | 7.14 | 9.69 | 10.97 |
| Scattered | 9.58 | 8.29 | 9.27 | 10.96 |

The WebP chunk reader used real lossless libwebp containers, with and without
metadata. Across six output layouts its median fell from 9.02–9.08 ns to
7.15–8.06 ns. Both parser studies used two entry placements, varied process
order and checked all outputs before timing. The qualified source reproduced
the timed machine code at both placements.

Of 1,655 frozen export requests, 91 changed. The combined executable sections
of those standalone Clang `-O3` products grew from 191,343 to 200,917 bytes.
The GCC 13 `-O2`/`-O3` and Clang 18 `-O0`/`-Os`/`-Oz` products matched
the parent's executable sections, relocations and disassembly. Across the 91
exports, 7,644 calls per product matched the parent on return value and complete
memory, including 3,640 rejected by admission. The timings above measure the
exported parser entry itself.

From `core`, build the native exporter and run the memory-effect cases with
each C compiler.

```sh
lake build
lake env lean Audit.lean
python3 bench/optimizer/result-ranges/check.py --cc clang
python3 bench/optimizer/result-ranges/check.py --cc gcc
```
