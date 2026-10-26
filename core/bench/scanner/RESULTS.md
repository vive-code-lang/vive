# Scanning length-prefixed frames

These historical measurements use `scanC`, a specialized Lean model/DSL-to-C emitter, rather than the ordinary `nativeC FILE` compiler for `.vive` procedures. They do not establish that these algorithms were implemented in ordinary Vive. C rendering, host adapters and the native toolchain remain separate trust boundaries.

The first scanner kept a byte index and loaded each header at `data[pos]`. It took **1.21× the C++ time and 1.24× the Rust time** on a short truncated input. All three took about the same time on 4,096 headers. Moving the scanner from ELF offset `0x1050` to `0x1000` removed the short-input penalty. [Original emitted C](evidence/index.c) · [Original 30 paired blocks](evidence/index.tsv) · [Link placement experiment](evidence/placement.tsv)

The revised emitter carries a pointer and remaining byte count. It reads the header, checks the payload fits, and advances the pointer without loading the payload. The loop compiles to **57 bytes**, against 56 for C++ `std::span`, 57 for Rust slices and 60 for the original lowering. All versions have a scalar load and a truncation branch and make no calls. Including the two common callers, each library contains 263 bytes of linked `.text`. Stripped shared objects occupy 13,056 bytes for Vive and C++ and 13,096 for Rust. [Measured symbols and file sizes](evidence/sizes.tsv)

| Input | Offset | Vive / C++ | Vive / Rust | Vive / original index |
|---|---|---:|---:|---:|
| Valid, 4,096 headers | 0x1050 | 1.003 [0.961, 1.070] | 1.002 [0.908, 1.065] | 1.003 [0.944, 1.060] |
| Valid, 4,096 headers | 0x1000 | 1.002 [0.944, 1.046] | 1.002 [0.946, 1.141] | 1.002 [0.922, 1.085] |
| Truncated at header 8 | 0x1050 | 1.000 [0.891, 1.116] | 1.003 [0.941, 1.081] | 0.810 [0.732, 0.871] |
| Truncated at header 8 | 0x1000 | 0.996 [0.918, 1.106] | 1.006 [0.876, 1.153] | 1.005 [0.922, 1.142] |
| Truncated at header 4,096 | 0x1050 | 1.002 [0.947, 1.104] | 1.002 [0.973, 1.082] | 1.002 [0.999, 1.104] |
| Truncated at header 4,096 | 0x1000 | 1.002 [0.964, 1.086] | 1.002 [0.985, 1.140] | 1.003 [0.964, 1.128] |
| Mixed short packets | 0x1050 | 0.960 [0.853, 0.996] | 0.960 [0.909, 0.975] | 0.845 [0.760, 0.873] |
| Mixed short packets | 0x1000 | 0.958 [0.914, 1.013] | 0.957 [0.922, 1.020] | 0.845 [0.814, 0.880] |

Each cell gives the median paired elapsed-time ratio and the range of the central 20 of 24 observations. A ratio below one favors the revised Vive scanner. The mixed input was introduced after choosing the lowering. It contains 128 shuffled packets, with two valid and two truncated at each length from 1 through 32 headers. The Vive median on this batch was 0.74 ns per header at the first offset and 0.73 at the second. [Raw times and execution order](evidence/timings.tsv)

## Scope and reproduction

Run `python3 bench/scanner/run.py /tmp/vive-scanner --cpu 86` from the project root with its Lean toolchain, Clang, Rust and GNU binutils on PATH. Choose a permitted CPU on another host. The recorded run used a shared Linux VM with a Xeon Platinum 8573C, pinned to logical CPU 86. Clang and Clang++ 18.1.3 compiled emitted C and C++20 at `-O3`. Rust 1.95.0 (LLVM 22.1.2) compiled the safe slice loop at optimization level 3. Each frontend targets x86-64-v3. The Rust unsafe operation constructs the input slice at the C ABI boundary. Length zero returns before that conversion.

Every valid input must return its frame count. Truncation must return the complemented zero-based header offset. Each implementation at each layout matched an independent Python oracle on 1,627 edge inputs and each of the 131 timed packets. Edge inputs include null with length zero, all prefixes of a stream containing a maximal 255-byte frame, and all strings up to length five over four selected byte values.

The long valid packet is 111,581 bytes. Truncating its eighth or final payload by one byte gives 271 and 111,580 bytes. The mixed batch is 34,843 bytes. The timed loop repeatedly scans warmed inputs through a separately compiled caller and uses each result in a checked sum. Every ordering of the four implementations occurs once per case and link layout. The measurement covers cached header scans, early exits and native call overhead on these backends. Streaming I/O, payload processing, executable startup and whole-program size require different probes.
