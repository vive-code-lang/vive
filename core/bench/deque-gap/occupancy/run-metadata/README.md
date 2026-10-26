# Circular-run slot metadata

The generic run representation made 65,536-word deque lifecycles take 2.99–3.24× the time of the current checked implementation at all four heads. Every interquartile interval is above 2.94×. Word HashMap iteration also slowed. The original slot layout stays in production.

The experiment uses `3006fd1`. The alternative represents occupied cells by a first physical index and a length while they form one circular run. An interior hole or disjoint insert materializes ordinary occupancy flags in space reserved at the original allocation. Growing an unwrapped run retains its original indices. Growing a partial wrapped run materializes both occupied pieces. Native code checks bounds and occupancy on every operation, and generated destructors use the same membership query. Materialization is runtime storage support. The deque and map algorithms are the existing checked Vive source. The allocation extent and refusal edges remain the same. The descriptor gains one machine word. [Two-file experiment patch](source/runtime.patch)

A second diagnostic only removes the destination occupancy read from the source-level deque growth move. It keeps both numeric bounds, the source-presence test, all writes and all other failure edges. It took 1.200–1.293× checked time for words and 0.972–0.982× for owners. Those are compiled-client timings. They do not prove a general sparse move can omit that check.

| 65,536-element client | Mode 0 | Mode 1 | Mode 2 | Mode 3 |
|---|---:|---:|---:|---:|
| Word deque, run / checked | 3.008 | 2.991 | 3.004 | 3.244 |
| Owning deque, run / checked | 1.235 | 1.258 | 1.288 | 1.320 |
| Word HashMap, run / checked | 1.109 | 1.141 | 1.043 | 1.062 |
| Owning HashMap, run / checked | 1.030 | 1.030 | 1.019 | 1.037 |

Deque modes place the head at zero, one quarter, one half or three quarters. Map modes are dense shared, dense consuming, sparse shared and sparse consuming. Every cell includes construction and destruction. At half head, the ordinary word deque took 1.263× Rust. The candidate took 3.794× Rust. [Full ratios with quartiles](ratios.tsv) · [Deque clients](../../shorter-ring/README.md) · [HashMap clients](../../../map-iteration/README.md)

The independent model checked 720,948 states and transitions per sanitizer toolchain, including arbitrary sparse masks, rotated origins, failed growth, and same-bank moves. The existing suites passed 40,356 sparse, 7,072 wrapped, 48 early-stop, 20,964 rotation, 8,530 map and 326 partial-drop histories under both Clang and GCC ASan/UBSan. The Lean lemmas prove membership for endpoint inserts/removals, arbitrary removal from a full ring, cap changes and the two spans used to materialize a run. They model index membership. The native C implementation was tested against the independent model. [Checks](checks/) · [Lean model](source/RunRange.lean) · [Native storage model test](source/storage_model.c)

All 400 release digest checks and 80 comparisons of six allocator components passed. The timing run retained all 1,344 rows and 112 pilots on CPU 30. The 16 cases have 24 balanced orders each. No rows were excluded. Intervals spanned 72.98–731.18 ms. All 44 intervals below 100 ms came from the Rust word-map arm. Other work on this shared host ran on separate cores. [Plan](PLAN) · [Timing samples](timings.tsv) · [Original process dispatch](dispatch.jsonl.gz) · [Build, allocator and digest outputs](source/build.jsonl.gz)
