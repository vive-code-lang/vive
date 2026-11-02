# Rust76 query node linkage

`defradb-query-node-linker` restores Rust DefraDB at `76e33a06`, installs the real Vive query policies at `6ca5741a`, and builds five Cargo link treatments. Each has a timed node, an independently traced node, an allocation-counted node and a named-symbol companion. The receiver runs the same registered application and checks its returned document rows, poll and next-call counts, page metadata, errors and digest.

The default times the offset-page and exhausted-offset queries, in fresh and initialized states, over two balanced five-process blocks. `--original` uses all twelve cases and the retained 720-group launch order. `--events symbols` compares the exact text of the timed and named executables and locates calls to the checked policy exports. `--events regrade` validates the original raw run with its independent query oracle and reports all 960 reviewer comparisons.

`defradb-query-node-shipping` uses the same application and input states. It compares handwritten Rust with Core policies generated to Rust or C by each frozen issuer. The Core source view for each issuer includes its corresponding port adapters. Pass `--all-cases` to use all twelve registered queries or `--case` for a specific case.

For a fresh Linux build, supply an existing Rust DefraDB Git checkout, Clang 18, LLVM ar 18, Lean 4.19, Rust 1.99.1 and the locked Cargo dependencies in the offline Cargo cache. Shared prepared products can be reused for checks and clocks.

```sh
export VIVE_BENCH_DEFRADB_RUST=/path/to/defradb-rust
./benchmarks/bench study defradb-query-node-linker
./benchmarks/bench study defradb-query-node-linker --events regrade --artifacts /tmp/query-original
./benchmarks/bench study defradb-query-node-linker --events symbols --artifacts /tmp/query-code
./benchmarks/bench study defradb-query-node-shipping --all-cases --blocks 10 --cpu 4 --artifacts /tmp/query-frozen
```

[Application timings, compiler inputs and linked call sites](../../../results/2026-11-02-history/defradb-query-node-linker.md)
