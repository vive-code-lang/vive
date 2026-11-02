# Unread vector cursor and drain lifetimes

These studies run the checked vector and drain workload that introduced an unread extent for a compacting cursor. A call constructs the input, opens the iterator or drain, observes its length and borrowed view, consumes or drops the remaining elements and returns a digest. The two exports store either machine words or separately allocated owners. Rust and Clang++ implement the same seven operations independently.

```sh
./benchmarks/bench study core-unread-cursor-state-clocks
./benchmarks/bench study core-unread-cursor-relative-bounds
./benchmarks/bench study core-unread-cursor-state-clocks -- --list-cases
./benchmarks/bench study core-unread-cursor-state-clocks -- --shipping --case cursor_word-65536-2-clock-first
./benchmarks/bench study core-unread-cursor-state-clocks -- --state-issuer after --case cursor_word-65536-2-clock-first
```

The first default consumes a 4,096-word iterator forward with five implementations. The stock source maintains a separate count. The selected source derives the count from the compaction cursor. A third source retains and updates the stock count but obtains the borrowed view's length from the compaction cursor. That control separates removal of the stored field from the way the view is opened. The second default alternates the two ends of a 65,536-word cursor. It compares the stock and selected implementations with the retired C runtime change that checks a range relative to the unread window.

The numerical mode selects the operation.

| Mode | Complete call |
| --- | --- |
| 0 | Skip the cursor and pop all elements from the back |
| 1 | Consume the full iterator forward |
| 2 | Read both unread endpoints and consume alternately from the front and back |
| 3 | Drain the full vector forward |
| 4 | Read both endpoints and drain the middle half alternately |
| 5 | Open a prefix drain, consume one element and drop the rest |
| 6 | Open and close an empty drain in the middle |

Every child checks the complete returned digest against the original source model. The clock starts immediately before the loop of complete calls. The reports keep that interval separate from process wall time, process CPU utilization and busy ticks on the SMT sibling. The quick defaults use two opposite arm orders, a 4 ms calibration and a 30 ms target. The historical schedules use a 45 ms calibration, a 175 ms target and the original quiet-group rule.

```sh
# Run the original 36-cell five-arm schedule, or all 18 cells and six orders of the rejected trial.
./benchmarks/bench study core-unread-cursor-state-clocks -- --full --cpu 4 --artifacts /tmp/cursor-state
./benchmarks/bench study core-unread-cursor-relative-bounds -- --full --cpu 4 --artifacts /tmp/cursor-window

# Check every element count, operation and link order without collecting timings.
./benchmarks/bench study core-unread-cursor-relative-bounds -- --check-only --full --role single --role window
./benchmarks/bench study core-unread-cursor-relative-bounds -- --check-only --full --role single --role window --cc gcc-13

# Run the historical inputs using both unification issuers, Clang++ and Rust.
./benchmarks/bench study core-unread-cursor-state-clocks -- --shipping --all-cases --blocks 4 --require-quiet
```

The sources and one-time product cache are selected with `--repo` and `--cache`. Use the same `--controls DIR` when comparing separate product caches so Rust embeds the same source path in both builds. A cold build needs Git history, Lean/Lake 4.19.0, Clang 18, Rust 1.88 and Linux x86-64. The program links the original driver and each kernel in both orders. `--stock-core`, `--single-core`, `--reviewed-core`, `--before-core` and `--core` select existing compiler products. The normal state arm uses the timed candidate at `581e3f8b`. The relative-window patch applies to the reviewed implementation at `e077e698`. The stock program comes from `c9266b03`. Its original standalone issuer at `09886a5a` has the same compiler and runtime sources in the public `fd05c728` Core tree.

Add `--guest` to count instructions, data accesses and simulated branches inside one exported call with Valgrind Callgrind. The process resolves dynamic symbols before entering the measured function.

Use `--report FILE` for per-arm nanoseconds and paired ratios and `--artifacts DIR` for the per-child and per-group JSONL tapes. Each tape identifies the arm, input, order, repeat count, returned digest and measured interval. The product cache retains every emitted C unit, relocatable object and linked executable. [Original source and results](../../../../core/bench/vector-cursor-slice/README.md) · [Measured replay](../../../results/2026-11-02-history/evidence/research/core-unread-cursor-clocks.md)

Use `--placement` on the state study to relink the same historical and current stock and single-cursor objects with 0, 16, 32 and 48 bytes of text padding. Its default measures the full forward word drain. The report gives actual entry addresses, offsets and paired ratios, and the artifact directory retains every executable and child record. This control separates changes in the compiler or source form from variation across code placements.

## Earlier Rust and C++ comparisons

The first comparison issued the checked workload at `e71f3165` and ran it with Rust 1.88. The next issued it at `fd05c728` and added Clang++ 18. Both cover 56 geometries across words and heap-owning elements, lengths 4,096 and 65,536, all seven operations and both link orders. The later five-arm comparison kept all 28 larger geometries and eight smaller ones. These earlier profiles include the other 20 smaller combinations, covering modes 0, 2, 4, 5 and 6 for both element types and link orders.

```sh
./benchmarks/bench study core-unread-cursor-state-clocks -- --historical-profile vive-rust
./benchmarks/bench study core-unread-cursor-state-clocks -- --historical-profile vive-rust-cpp
./benchmarks/bench study core-unread-cursor-state-clocks -- --historical-profile vive-rust --all-cases
./benchmarks/bench study core-unread-cursor-state-clocks -- --historical-profile vive-rust-cpp --full --cpu 4
```

The two quick commands time a 4,096-word partial prefix drain and a 4,096-owner alternating iterator, respectively. `--all-cases` runs the same short clock on every geometry. `--full` uses the original 175 ms target and eight alternating orders for the Rust pair or all six orders for the C++ and Rust triple. The original `measure.py` supplies the digest model for every child. `--first-core` and `--stock-core` select already-built issuers for the pair and triple.

To regrade the retained observations, pass the published receipt. The receiver checks every returned digest, re-evaluates quiet-group admission, and uses the historical ratio writer to reproduce the tables. It also accepts an original directory containing `environment.json`, `cursor-protocol.json`, `cursor-samples.jsonl` and `cursor-groups.jsonl`. [Original and fresh measurements](../../../results/2026-11-02-history/evidence/research/core-unread-cursor-original-profiles.md)

```sh
tape=benchmarks/results/2026-11-02-history/evidence/research/core-unread-cursor-original-profiles.json.gz
./benchmarks/bench study core-unread-cursor-state-clocks -- --historical-profile vive-rust --grade-tape "$tape" --artifacts /tmp/cursor-rust-grade
./benchmarks/bench study core-unread-cursor-state-clocks -- --historical-profile vive-rust-cpp --grade-tape "$tape" --artifacts /tmp/cursor-cpp-grade
```
