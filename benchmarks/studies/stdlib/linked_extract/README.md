# Prepared linked-list extraction

Each worker starts with a populated list, mutates visited values, unlinks matching nodes and folds the yielded values. The driver stops the clock before draining the surviving nodes. Both sequences contribute to the checked result. The seven inputs cover an empty list, a mixed 16-node list, exhaustive 65,536-node traversals with three removal densities, an eight-yield limit and a one-in-eight removal over 4,096 nodes. [Original operation and controls](../../../../core/bench/linked-extract)

The historical checked extractor at `1883e4d53` and the prior cursor use the `1edbd3ab4` compiler. Rust 1.88 calls `LinkedList::extract_if`. Clang++ 18 walks and erases from `std::list`. The elapsed study runs every pair in both original link placements. The instruction study counts the inclusive `extract_work` region in the first placement.

On x86-64 Linux, put Lean 4.19.0, Clang/Clang++ 18 and Valgrind on PATH. The first run builds the compiler and workers from the public Git history. Both studies share their cache.

```sh
export CC=clang-18 CXX=clang++-18 RUSTC="$(rustup which --toolchain 1.88.0 rustc)"
export VIVE_LINKED_EXTRACT_CACHE=/tmp/vive-linked-extract
./benchmarks/bench study stdlib-linked-extract-clocks
./benchmarks/bench study stdlib-linked-extract-instructions
./benchmarks/bench study stdlib-linked-extract-clocks --regrade-only
./benchmarks/bench study stdlib-linked-extract-clocks --all --original-order --batch-divisor 4 --out /tmp/list-clocks.json
./benchmarks/bench study stdlib-linked-extract-instructions --all --out /tmp/list-instructions
```

The defaults use the mixed 16-node input. Select one geometry with `--input keep-all`. For sustained elapsed comparisons, pass an available physical CPU to `--cpu`, its idle sibling to `--sibling` and `--min-cpu-wall 0.98`. The saved clock report includes child CPU service, sibling activity, pair order, elapsed time and complete digests. The instruction output includes the raw Callgrind files, TSV and original-versus-fresh comparison.

On a Xeon Platinum 8573C, cold issuer preparation took 70.07 s. Building all eight workers with the issuer cached took 1.37 s. The cached clock and instruction defaults took 0.21 s and 1.13 s. All 28 fresh instruction counts matched the published values. The original 930 children reproduce 42 elapsed rows, and fresh quarter-batch schedules took 43.10 s and 21.73 s. The 65,536-node keep-all walk used 1,441,838 guest instructions versus Rust's 786,461, while its elapsed ratio to Rust was 0.948–0.968 across both fresh schedules and placements. [Qualification and per-cell results](qualification.json)
