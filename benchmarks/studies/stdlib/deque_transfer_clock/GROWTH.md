# Four-arm deque growth clocks

These two R010 studies run the original checked `preserve`, `full` and `spare` source policies against Rust 1.88 `VecDeque`. The wrapper calls build and consume wrapped rings of words or separately allocated two-word owners. The transfer calls also exercise split, append, reserve and incremental growth. Each native interval includes construction, the selected operation, ordered consumption and destruction. An independent operation model checks the resulting sequence digest before timing and the repeated digest from every timed child. [Historical workloads and policies](https://github.com/vive-code-lang/vive/tree/133958442006b77beca2ea52657c76e18128de30/core/bench/deque-transfer) · [Wrapped clients](https://github.com/vive-code-lang/vive/tree/133958442006b77beca2ea52657c76e18128de30/core/bench/deque-gap)

The original wrapper schedule covers four modes and the transfer schedule covers ten. Both cross 4,096 and 65,536 elements, word and owner storage, and driver-first and kernel-first linking. Every cell has eight balanced four-child blocks. Two pilots per arm calibrate a 175 ms native interval. All four children must have zero busy ticks on the SMT sibling and a process CPU/wall ratio of at least 0.98. Rejected blocks are retained and repeated. The full and spare policies are judged against preserve in both link orders. A faster cell needs paired medians at or below 0.95 and upper quartiles below 1. A slower cell needs medians at or above 1.05 and lower quartiles above 1. [Original schedule denominators](original-scopes.json) · [Source and issuer revisions](growth-sources.json)

On Linux with Clang and Clang++ 18, Rust 1.88, Lean 4.19 and an idle SMT sibling, the default runs one original geometry in both link orders at a 20 ms target. The examples use logical CPU 18. Choose an available physical core for a new recording. A shared cache reuses the source-built compiler and clients. Use a fresh artifact directory for each run.

```sh
./benchmarks/bench study stdlib-deque-growth-existing-clock --cache /tmp/deque-growth --cpu 18 --artifacts /tmp/wrap-quick
./benchmarks/bench study stdlib-deque-growth-transfer-clock --cache /tmp/deque-growth --cpu 18 --artifacts /tmp/transfer-quick
./benchmarks/bench study stdlib-deque-growth-transfer-clock --profile original --cache /tmp/deque-growth --cpu 18 --artifacts /tmp/transfer-full
./benchmarks/bench study stdlib-deque-growth-existing-clock --profile recorded --cache /tmp/deque-growth --artifacts /tmp/wrap-recorded
```

`--profile original` executes the complete native schedule. `--profile recorded` regrades all 1,868 or 4,652 retained physical children, including pilots, unsuccessful offers, status, sibling admission and repeated digests. It verifies both original ratio tables and both full-precision policy selections. `--profile qualify` checks every original mode on six sizes, including zero and one, for all 16 linked programs per study. `--profile histories` builds the historical frontend and runs the original allocation, refusal, custody and reference suites for each checked policy.

`--profile controls` compares the selected source on the frozen pre-unification and post-unification Core compilers with Clang++ and Rust. It measures a 4,096-word and a 4,096-owner consumer in both link orders. `--seed` changes balanced order. `--profile controls-qualify` runs all 384 wrapper or 960 transfer output checks. To reuse checked compilers, pass their `core/` directories with `--before-core` and `--after-core`. Clang++ uses `std::deque` and separately owns the same two-word payloads. Its container allocates blocks as they are needed. The reserve-and-fill comparison with Rust and Vive therefore includes their explicit reservation and the C++ container's incremental allocation.

`--profile attribution` uses a separate allocation observer and Valgrind Callgrind for one complete call per measured control and link order. The transfer-only `--profile placement` changes only Clang's inlining hints for the frozen `fill_word` and shared deque push helpers, individually and together. It checks all ten transfer modes at six sizes before profiling and timing the 4,096-word reserved refill. Each variant executes the generated range, allocation and occupancy checks. These diagnostic counts and native clocks have separate denominators.

## Measured results

On a Xeon Platinum 8573C, all 32 wrapper policy decisions and 78 of 80 transfer policy decisions reproduced. The two changes were spare-policy owned appends in mode 2. The 4,096-element cell crossed the 5% slower threshold and the 65,536-element cell fell below it. The original tapes and fresh schedules reached identical totals for each disposition.

The frozen before and after compilers emitted different C text and identical Clang kernel objects, driver objects and linked executables for all four clients. The following ranges are paired medians from two seeds and both link orders, for 4,096 elements.

| Consumer | After/before | After/Clang++ | After/Rust |
|---|---:|---:|---:|
| Wrapped words, mode 0 | 0.991–1.020 | 0.639–0.898 | 0.761–1.160 |
| Wrapped owners, mode 3 | 0.985–1.022 | 0.926–0.988 | 0.965–0.986 |
| Reserved word fill, mode 8 | 0.989–1.023 | 1.293–1.343 | 1.611–1.774 |
| Owned append with growth, mode 3 | 0.983–1.029 | 2.086–2.248 | 1.122–1.198 |

The reserved fill added 2,560 words to an initial 1,536. Vive and Rust each allocated and freed one backing and resized once. The C++ segmented deque allocated and freed 72 objects. In the frozen checked binary, the exported call executed 242,612 guest instructions, including 40,990 in `fill_word` and 97,280 in its shared push helper. Inlining `fill_word` alone brought the complete call to 148,918 instructions and 0.597–0.659 of its elapsed time. Inlining only the push helper gave 198,113 instructions and 0.684–0.777. All ten transfer modes passed in both link orders for every treatment. The owned append has different allocation and settlement work. The placement experiment measures the word refill. [Reserved word fill placement, #273](https://github.com/vive-code-lang/vive/issues/273) · [Owned append with receiver growth, #274](https://github.com/vive-code-lang/vive/issues/274)

The fresh source-built observations, recorded selections, native output checks and measured placement effects are in [qualification](growth-qualification.json) and [raw fresh observations](growth-observations.json.gz). The historical physical child tapes are under [original wrapper](original/growth-existing) and [original transfer](original/growth-transfer).
