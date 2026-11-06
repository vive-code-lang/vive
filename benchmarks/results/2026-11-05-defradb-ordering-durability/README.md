# DefraDB ordering and durable patches

Core’s copied-owner export and affine loop guard reduced the runtime of a 16-field ordering decision by about one third on both machines. The port’s Rust query planner now calls the checked ordering procedure directly on its existing field names and slices. Vive’s journal also supports sharing one data sync across pipelined requests.

## Native ordering runtime

Median nanoseconds per decision over 32 counterbalanced blocks. All four arms use the maintained independent caller, allocate and copy each supplied frame, decide, and release the copy. The mix includes forward order, reverse order, a first-field mismatch, and a last-field mismatch. The 64-field input was held out of development. The baseline Core revision is `98831c906`. The changes are [copied-owner admission](https://github.com/vive-code-lang/vive/commit/29796ba89) and [affine stream bounds](https://github.com/vive-code-lang/vive/commit/d1aef6268).

| Host | Fields | Previous Vive | Current Vive | Clang C++ | Rust |
|---|---:|---:|---:|---:|---:|
| Apple M5 Max | 2 | 38.1 | 26.2 | 29.4 | 25.3 |
| Apple M5 Max | 16 | 62.5 | 42.2 | 56.1 | 48.6 |
| Apple M5 Max | 64 | 123.3 | 81.5 | 124.7 | 108.2 |
| Xeon Platinum 8573C | 2 | 33.1 | 17.9 | 19.6 | 17.7 |
| Xeon Platinum 8573C | 16 | 44.2 | 28.7 | 40.1 | 34.1 |
| Xeon Platinum 8573C | 64 | 114.0 | 75.2 | 122.8 | 107.4 |

The copied export admits the allocation under its real bank and epoch policy and uses the caller’s allocator. Workers and callees that require banks still receive them. In the ordering loop, SSA supplies two streams with strides three and two. The compiler derives one division-based test for all five loads. If the frame is short, the checked loop can still report an early mismatch. All 1,013 differential frames agreed, including truncated and wrapping layouts. Allocator failure, admission refusal, and observed receipts were checked separately.

A second suite run also found that word-buffer compaction fell from 0.662 to 0.479 ns per payload word. Byte summation produced identical native function instructions. Its first 20-block comparison showed a 13.8% slowdown. A fresh 40-block run measured a ratio of 1.009 with a 95% interval of 0.982–1.026. Both runs are retained.

## Borrowed inputs in the planner

The actual query crate passed all 650 library tests. The public ordering helper made zero Rust allocator calls on the first-call cases and across 40,000 repeated calls. The generated helper also matched the independent original-name corpus on 251,199 cases. In a separate M5 clock on 16 fields, a forward match took 37.0 ns for the borrowed Vive helper and 32.1 ns for the original Rust helper. Mixed directions took 26.2 and 35.1 ns respectively. Rebuilding the name table and packing the full frame on each call took about 1.3 μs including the decision. The port uses the borrowed path. [Port integration](https://github.com/vive-code-lang/vive/commit/be81f7060)

## Compiler time

The following M5 medians come from native Lean clocks built at each revision. The planning clock repeats loop discovery, recurrence and span analysis, and ordered candidate construction on an already checked procedure. The export clock loads, checks, lowers, and renders C in process. Both clocks consume their outputs.

| Procedure | Planning before → after | Complete C export before → after |
|---|---:|---:|
| DefraDB ordering | 24.17 → 24.40 μs | 0.624 → 0.666 ms |
| Owned prefix transform | 22.81 → 23.59 μs | 0.726 → 0.739 ms |
| Acyclic scalar control | 0.066 → 0.064 μs | 0.175 → 0.175 ms |

The ordering export costs about 42 μs more on this clock. It emits both the fitted loop and the checked fallback. Complete export and native execution are separate measurements.

## Durable patches

The same HTTP PATCH took **0.369 ms on Vive, 0.861 ms on Go and 1.185 ms on Rust** on the Xeon. Each number is the median of six trial medians, with 64 alternating updates to the same integer field in each trial. All arms used fresh directories on the same overlay filesystem and a fresh loopback connection per request. Every server generated the same document ID and recovered the last acknowledged value after a process kill.

Vive ran its bounded two-field REST service and canonical typed client at Clang -O2. All 51 generated C units and headers used for the REST run matched the final compiler output byte for byte. The pinned Go server used optimized Go code with Badger's WithSyncWrites(true). The unmodified pinned Rust server used the Cargo release profile and immediate durability. The workload measures one document and one field on these three services. Their storage layouts and broader feature sets differ.

The journal throughput experiment sends framed natural-ID patches over stdin. With 512 patches, including journal setup and seed writes, the immediate path made 515 data syncs and the grouped path made five on this run. The marginal runtime between 128 and 512 patches fell from 127.8 to 10.1 μs per patch. For a caller waiting after every patch, the group contains one write. The integration test pauses the real sync, refuses it, interrupts the process after acknowledgements, and sends a partially received next request. It also retries a refused synchronous append in the same process. [Grouped journal](https://github.com/vive-code-lang/vive/commit/d92d64b80) · [Synchronous retry](https://github.com/vive-code-lang/vive/commit/ab8bd14da)

## Reproduction

The ordering microbenchmarks used native CPU tuning with Apple Clang 21 and rustc 1.96 on M5, and Clang 18.1.3 and rustc 1.88 on the Xeon. Run the maintained shapes against two built checkouts with the following command.

```sh
./benchmarks/bench run defradb-ordering-two defradb-ordering-sixteen defradb-ordering-pack-sixteen \
  --before /path/to/98831c906 --after /path/to/current --out /tmp/vive-ordering
```

Run the Linux application comparison with the [durable REST study](../../studies/defradb/README.md). Restore the raw observations, held-out driver, and compiler clocks with `python3 scripts/artifacts.py restore defradb-ordering-durability`. The raw data are in the [private evidence asset](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/defradb-ordering-durability-20261105.tar.gz).
