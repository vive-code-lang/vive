# Checked overlapping byte copies

The periodic study measures 32 calls to `vive_copy_between` inside each native process. Its C driver constructs independent guarded buffers and checks the complete post-call frame against a bytewise reference. It covers forward and backward overlaps, adjacent ranges, and disjoint copies. The compared programs use the same public checked frame.

Run the bounded original geometry with the prepared tools or cache.

```sh
./benchmarks/bench study core-periodic-overlap-copy-instructions --cache /tmp/vive-copy-cache --artifacts /tmp/periodic-copy
./benchmarks/bench study core-mutable-cursor-copy-instructions --cache /tmp/vive-copy-cache --artifacts /tmp/mutable-copy
```

The periodic default measures all 13 original native images with 8,192 bytes and distance 15. Four images use the held and periodic-copy Core compilers with Clang 18 or GCC 13. Three ordinary, three whole-program LTO and three tuned LTO peers use Rust 1.97.1, Clang++ 18 or G++ 13. The receiver emits all five checked C roots from the original matrix, compiles the measured copy and preserves the public frame wrapper used by the C++ and Rust controls. The default can run independent deterministic instruction observers concurrently. Use `--jobs 1` for one child at a time.

The mutable-cursor default measures the same large overlap through the original held and broad argument-cursor compilers, followed by the tuned Rust and Clang++ programs. Its actual issuer pair is `61f8d461` and `7b11e43b`. The narrowed `84cbcdfc` compiler produces the same complete C and optimized object for this input. The receiver records that source and object comparison separately. It hardlinks each executable to one fixed `subject` name before the next marked child, as the producer did.

Append `--full` to run all 624 periodic processes or the 112 mutable-cursor processes serially in their recorded orders. The first schedule spans eight byte counts and six overlap distances. The second spans 14 geometries and two opposite four-program orders. Every row retains its own original and current guest instruction totals, process ID and frame count. Append `--history` to read the original rows. The neighboring APNG and EBML clients have separate measurement scopes.

A cold source run needs Linux x86-64, the pinned Lean toolchain, Clang and GCC 18/13 respectively, Rust 1.97.1 and Callgrind. Use `--lake PATH` or `--rustc PATH` to choose the installed executables. `--repo PATH` accepts a Git checkout containing the public source bases. The cache retains the issued C, C++ and Rust control build commands, and native programs. The marked interval excludes source preparation and compilation.
