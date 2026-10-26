# Two-buffer FIFO results

At 65,536 words, filling and draining the two-buffer FIFO took 2.567× the checked ring and 2.134× Rust. It transferred all 65,536 items from the back to the front in one refill and retained two backings of 65,536 slots each. The ring retained one. In the alternating case, the two-buffer FIFO took 1.354× the ring and 1.457× Rust. Early teardown favored the two-buffer word client at 0.758× the ring. Its Rust ratio of 1.055 had a descriptive IQR of 0.999–1.120.

| 65,536 pushes | Words / ring | Words / Rust | Owners / ring | Owners / Rust |
|---|---:|---:|---:|---:|
| Fill and drain | 2.567 | 2.134 | 1.078 | 1.121 |
| Batches of 256 | 1.143 | 0.912 | 0.928 | 0.925 |
| Alternating at 1,024 | 1.354 | 1.457 | 0.974 | 0.918 |
| Early teardown | 0.758 | 1.055 | 1.078 | 1.246 |

With two-word owners, batches and alternating operations favored the two-buffer FIFO. Filling and draining or destroying the partially consumed queue favored the ring. These are complete lifecycles on successful allocation. A refill can refuse before returning a live item. The checked ring pop does not allocate. This benchmark exercises the FIFO adapters; the public deque also provides operations such as rotation, indexed reads and end edits. [Schedules and cleanup semantics](README.md) · [All medians and quartiles, including C++](results/ratios.tsv)

The separate native traces report actual state at entry to cleanup. At 65K alternating, the FIFO front/back capacities were 1,025/2,048, against 2,048 for the ring. It made 64 refills transferring 65,536 elements in total. In the early case, both FIFO backings had capacity 32,768 and both representations had 49,152 live elements when cleanup started. The refill volume excludes reversals and swaps used by explicit cleanup. All observed owning allocations were released once in FIFO order with the expected two words. [Capacity rows](results/capacity/capacities.tsv) · [Instrumented C](results/capacity/) · [Uninstrumented measured C](results/sources/)

Both Vive clients use the same `c46416a` archive, compiler and runtime. The archive passed the 5,465-declaration audit. The four native arms passed the small reference checks and all 64 allocation audits. All 1,536 timings matched original process output and each of 384 paired groups contained one complete four-arm order. All 24 orders occurred in each cell. Timed children had CPU mask {30} at launch. The 128 pilots and all 1,536 measured intervals were retained. Measured intervals lasted 157.94–548.55 ms. Work on other host cores overlapped the run. [Timings](results/timings.tsv) · [Original timing dispatch](results/dispatch.jsonl.gz) · [Environment](results/environment.json)

The qualification phase recorded 417 child processes and the capacity audit recorded 164, including builds and all 160 native traces. The timing phase recorded 1,664. The timed and instrumented binaries are distinct. [Allocator counts](results/allocations.tsv) · [Qualification dispatch](results/prepare-dispatch.jsonl.gz) · [Capacity dispatch](results/capacity-dispatch.jsonl.gz) · [Source archive and build](results/build.jsonl.gz)
