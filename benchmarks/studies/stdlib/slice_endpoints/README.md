# Shared slice endpoints

Measure `first`, `last` and `is_empty` on slices of owning two-word elements. Each original interval queries 64 prebuilt views 64 times and includes the common loop and digest. Before the interval, the driver checks all 2,145 valid subranges of the 64 owners, including the returned reference and its payload. The empty, singleton, alternating and mixed tapes all use the same C host.

```sh
./benchmarks/bench study stdlib-shared-slice-endpoint-instructions
./benchmarks/bench study stdlib-shared-slice-endpoint-instructions --original
./benchmarks/bench study stdlib-shared-slice-endpoint-instructions --edition frozen --original
```

Use Linux x86-64-v3, Valgrind with Callgrind headers, Clang 18, Rust 1.88 and Lean 4.19. The first command runs one tape per operation. `--original` selects all twelve combinations. `--prepare-only --cache DIR` builds the programs ahead of measurement, and `--artifacts DIR` retains each raw profile, stdout, stderr and the combined result. The public `5616ea4ab` Core compiler matches the C78 compiler sources and build files. The retained Git patch restores the selected endpoint declarations and their checked caller. The issuer’s normal Lean resolver locates the actual specialized workers before the C adapter is compiled.

The historical edition compares the checked functions to Rust slice methods. The frozen edition runs the same selected library with the pre- and post-unification compilers and both Rust and C++ `std::span` controls. The post-unification frontend includes storage directly, so its source view omits the old built-in import. The generated empty-query worker can take the view by value. The adapter follows the emitted signature, while the same host still checks every returned address. [Measured results](../../../results/2026-11-02-history/shared-slice-endpoints.md)
