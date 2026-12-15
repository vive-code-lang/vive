# Range checks at loop entry

A common loop stops when a cursor reaches a caller-supplied word. It may increment the cursor before reading a cell. Vive can specialize this loop when the current cursor is at or below the stop and the stop is a valid index in the selected owner. The compiler tests both conditions once when control enters the header. If the guard fails, the original loop runs from its actual cursor and may still produce a partial result or report an error. [Entry predicate](../../../Vive/Analysis/LoopGuard.lean) · [Fold over a caller-selected interval](scan.vive)

The specialized region includes the header. The compiler seeds its order analysis with `cursor ≤ stop` and `stop < length`, then solves the real control-flow graph, including internal backedges. On the unequal edge a known weak order becomes strict. After a unit increment, the cursor is still at most the stop. A successful store preserves all word values and owner lengths tracked by this analysis. Only accesses proved in bounds on every incoming path lose their checks. A change to the stop, cursor or owner can invalidate the proof. A jump from outside into the middle of the original loop retains its checks. [Transfer rules](../../../Vive/Analysis/CursorTransfer.lean) · [Raw-machine proof for stores](../../../Vive/Analysis/CursorStep.lean) · [Region and label mapping](../../../Vive/Analysis/LoopRegion.lean)

The [planner](../../../Vive/Core/Optimize/Versions.lean) checks for a
word access that still needs a bound before projecting the reachable
part of each natural loop. An entry guard names one owner. The
[selector](../../../Vive/Core/Optimize/Loops/Select.lean) weighs the checks
saved and code growth against other ways of executing that loop. The
[bound proof](../../../Vive/Core/Native/GuardedBounds.lean) applies to the
Core machine. The C renderer, allocator and native compiler remain trusted.

The regression runner compares native calls with an unsigned scalar fold, covering wraparound, short buffers, zero iterations and a start beyond the stop. It also runs variants against the raw Core machine that change the stop or cursor, or bypass the header. The independent compaction workload uses distinct read and write indices, stores into the owner during the scan, and hashes the result in reverse. [Regression runner](../cursor-bounds/check.py) · [Original compaction source](../holdout/compact.vive)

From `core/`, run `python3 bench/optimizer/cursor-bounds/check.py`. For the four-way native comparison use [the holdout runner](../holdout/run.py) with an exact parent and candidate build, and their matching runtimes. [Compiler timing runner](../cursor-bounds/compile.py)

## Compaction holdout

Clean builds of parent `cefed2b` and compiler `d7f5e1a` compiled the original compaction source. The timed call allocates a private buffer, copies the input, compacts adjacent repeats, computes a reverse digest and releases the buffer. The Rust and C++ controls perform the same complete operation. All four implementations passed 64 untimed ABI checks. Clang 18.1.3 and Rust 1.95.0 targeted x86-64-v3 on a Xeon Platinum 8573C. Each ratio below is the median of 24 paired trials on CPU 68. Smaller is faster. [Source, controls and input generation](../holdout/README.md) · [576 native timings](results/compact-linux.tsv) · [Flags and quartiles](results/compact-linux.json)

| Payload words | Runs | Vive µs | Vive / parent | Vive / Rust | Vive / C++ |
| ---: | --- | ---: | ---: | ---: | ---: |
| 4,096 | Unique | 6.38 | 0.803 | 0.977 | 0.828 |
| 4,096 | Mixed | 3.86 | 0.884 | 0.982 | 0.500 |
| 4,096 | Long | 2.22 | 0.643 | 1.004 | 0.659 |
| 131,072 | Unique | 304.26 | 0.872 | 0.993 | 0.879 |
| 131,072 | Mixed | 431.01 | 0.927 | 0.917 | 0.960 |
| 131,072 | Long | 181.48 | 0.847 | 1.002 | 0.894 |

At 131,072 mixed words Vive finished ahead of Rust in all 24 pairs. Its time ratio had an interquartile range of 0.899–0.942. On long repeats at either size, Vive finished ahead of Rust in 11 of 24 pairs. The compiled entry grew from 290 to 713 bytes. The Rust and C++ entries were 747 and 323 bytes. These symbol sizes exclude separately compiled helpers. [Native build and per-case distributions](results/compact-linux.json)

The compaction export was the sole change across 362 existing compile/export requests from 111 example and benchmark sources. The other 141 successful outputs and 220 refusals were byte-identical. Both DefraDB limit and backward cursor adapters passed their native tests and emitted identical C on both builds. An exact release audit checked 4,191 public theorem declarations. [DefraDB native limit](https://github.com/vive-code-lang/vive/blob/d7f5e1aa24983d26567cd7c7cd1638d986b794de/ports/defradb/limit/native.vive) · [DefraDB native backward cursor](https://github.com/vive-code-lang/vive/blob/d7f5e1aa24983d26567cd7c7cd1638d986b794de/ports/defradb/cursor/native.vive)

Across 16 paired compiler trials on CPU 88, the median new/parent wall-time ratio for compaction was 1.011 (interquartile range 0.966–1.049), with separate medians of 5.20 and 5.21 ms for parent and candidate. The interval-fold fixture took 4.62 and 4.70 ms, with paired ratio 1.026 (1.019–1.041). The 1,024-site scatter case took 176.20 and 170.90 ms, with paired ratio 0.974 (0.954–1.000). [512 compiler samples](results/compile.tsv)
