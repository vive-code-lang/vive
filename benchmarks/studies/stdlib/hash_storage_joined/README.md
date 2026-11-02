# Hash-table clear and lifetime clocks

The original operator measures clear inside a complete hash-table workload. Each child prints its digest and enclosing lifetime. The C timer writes the number and total duration of its clear intervals under that child's PID. The grader joins the two records and uses the same admitted process groups for both sets of ratios.

```sh
./benchmarks/bench study stdlib-hash-storage-joined-clock
./benchmarks/bench study stdlib-hash-storage-joined-clock --history
./benchmarks/bench study stdlib-hash-storage-joined-clock --full --cpu 44
```

The default builds from public Git inputs on x86-64 Linux using Lean 4.19.0, Clang/Clang++ 18 and Rust 1.88.0. Supply `--cache DIR` to reuse a source build or `--products DIR` to measure prepared programs. `--out DIR` preserves raw process and interval files. The two six-cell measurement windows took 6.91 and 6.98 seconds on the qualification host after the programs were built.

## Original schedule

Revision `afdb750d6` supplied the checked compiler, collection library, Rust subjects, C caller and clear timer. The sixteen linked programs cover maps and sets with word or owning keys, two languages, and two orders for linking the caller, timer and collection. The original 64 cells cross those four table types with 4,096 or 65,536 entries, two link orders, and four modes. Mode 0 brackets a populated table without clearing it. Mode 1 clears the populated table, mode 3 clears a sparse table and refills it, and mode 4 clears an empty reserved table.

`--history` reruns the original replay over the preserved records at `ab051bcc4`. It reproduces all 64 clear rows and 64 lifetime rows from 1,812 distinct children, including 256 pilot children. Of 778 paired attempts, 512 passed the original CPU/wall and idle-sibling criteria. The children completed 159,996,157 clear brackets. `--full` runs the original 64-cell, two-role schedule with its 175 ms per-arm target, seed 809327 and eight admitted groups per cell.

The original dense 65,536-entry word map shows the difference between the two regions. Across the two link orders, checked clear took 387.556 and 390.007 µs against Rust's 2.503 and 2.498 µs. Their enclosing lifetimes were 1.1506 and 1.1498 ms for checked, and 1.1532 and 1.1548 ms for Rust. [Original process and ratio tables](https://github.com/vive-code-lang/vive/tree/ab051bcc47e83050ef9a063e33e00ec6289be092/core/bench/hash-storage/region/results)

## Bounded replay and C++ control

The default selects six cells that exercise every table type and mode, both sizes and both link orders. The original-role window keeps its eight paired groups and uses a 30 ms per-arm target. A separate window measures all six permutations of checked, Rust and Clang++ for each cell. The C++ word subjects use the later original `clock.cpp` at `1f1a424c7`. The owning subjects use the marked C++ collection bodies in `std_hash_common/storage.cpp`. Public staging reads `b883cb505`. Its three input files have the same Git objects as the `b244af0ca` files used for this qualification. Both call the same timer and use the original driver's complete digest. `--comparison original` and `--comparison cpp` select one window.

The fresh Xeon Platinum 8573C run built sixteen original-role programs and eight C++ programs. All 384 original-role and 192 C++ three-call functional controls passed. The original-role window retained 48 of 48 paired attempts, 120 children and 1,958,626 clear intervals. The C++ window retained 36 of 38 triples, 150 children and 2,259,428 intervals. Every admitted child had zero busy ticks on sibling CPU 53. Sixteen original-role ELF files matched byte-for-byte across two fresh source builds.

For the dense 65,536-entry word map in the three-role window, checked, Rust and C++ took 324.750, 2.115 and 386.029 µs inside clear. The enclosing lifetimes were 1.011, 0.995 and 1.772 ms. [Qualification](qualification.json) · [Both raw PID-joined windows](samples.json.gz)

The original sparse-bulk and occupied-directory bitmap trials changed the checked collection or compiler. Their historical measurements have separate subjects and schedules. The fresh C++ control here uses the original baseline checked library.

