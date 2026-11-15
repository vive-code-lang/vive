# When two checked scalar workers pay for a pthread

For two equally sized CRC workers, the first measured count with a clear runtime win in both schedules was **20,480 updates per worker on Xeon** and **24,576 on M5 Max**. A serial call running one worker with its sibling empty took **34–38 µs** and **39–42 µs** respectively at those counts. Splitting 32,768 and 2,048 updates across the two arms lost on both hosts in both directions. How much work the shorter arm can overlap matters more than the total pair size.

Each update advances the state through one implicit zero octet, equivalent to eight reflected IEEE CRC bit steps. The worker calls the existing checked library table step, the same recurrence the Surface PNG pair validator writes as eight scalar steps. Each worker gets its own initial state. This isolates register and cache-resident computation without loading a packet, decoding a file or allocating a buffer. Both complete parents have the same public ABI and publish both states. One calls the two workers serially. The other starts the right worker on a pthread, runs the left worker on the caller and joins. [Checked pair](../../studies/core/scoped_history/records/joined/scalar.vive) · [Library step](../../../core/std/crc32_step.vive) · [Surface PNG client](../../../surface/tests/algorithms/crc32/paired-chunks/source.vive)

## Runtime

Times are median µs per complete pair. A and B use ordering seeds 20261115 and 15062026, with 21 paired blocks each. The ratios are medians of the blockwise joined/serial ratios. Their intervals use the suite’s conservative 95% sign test. Marginal medians can differ in direction from a paired median, especially on M5.

| Host | Updates per worker | Serial → joined, A | A ratio [95%] | Serial → joined, B | B ratio [95%] |
| --- | ---: | ---: | ---: | ---: | ---: |
| Xeon | 16,384 | 54.6 → 56.4 | 1.033 [1.013, 1.045] | 54.6 → 55.7 | 1.019 [1.003, 1.046] |
| Xeon | 18,432 | 61.4 → 59.7 | 0.973 [0.950, 1.002] | 61.4 → 59.2 | 0.962 [0.950, 0.984] |
| Xeon | 20,480 | 68.2 → 62.4 | 0.914 [0.884, 0.942] | 68.2 → 62.4 | 0.908 [0.888, 0.922] |
| Xeon | 131,072 | 439.0 → 268.4 | 0.612 [0.606, 0.679] | 438.6 → 268.7 | 0.613 [0.609, 0.677] |
| M5 | 16,384 | 53.2 → 54.4 | 0.942 [0.854, 1.041] | 60.2 → 59.8 | 1.042 [0.926, 1.237] |
| M5 | 18,432 | 57.4 → 51.4 | 0.861 [0.803, 0.945] | 59.1 → 59.4 | 0.871 [0.834, 1.109] |
| M5 | 20,480 | 65.8 → 58.3 | 0.871 [0.839, 0.996] | 67.8 → 59.7 | 0.891 [0.792, 1.019] |
| M5 | 24,576 | 78.4 → 69.9 | 0.863 [0.751, 0.916] | 79.7 → 65.7 | 0.812 [0.760, 0.983] |
| M5 | 131,072 | 449.0 → 243.5 | 0.551 [0.495, 0.640] | 483.1 → 254.2 | 0.523 [0.463, 0.692] |

At 18,432 updates each, both paired medians favored the joined path on each machine, and one of each host’s two intervals still included equality. When the work was balanced at 131,072 updates each, the native pair took 61% of serial time on Xeon and 52–55% on M5. This range applies to this CRC recurrence and pthread implementation.

A zero-work joined pair took 27.7–28.4 µs on Xeon and 17.4–21.4 µs on M5. The serial empty pair was roughly 2–3 ns. Several empty M5 serial blocks reported zero elapsed at the timer’s resolution, so the reader omits their ratios. With 2,048 foreground and 32,768 child updates, the joined path took 1.44× serial time on Xeon and 1.31–1.41× on M5. With the counts reversed, it took 1.30–1.31× and 1.09–1.13×. Giving a single arm all 65,536 updates also lost in both orientations.

## Reproduce

The source base was `1b656266b`. The [study revision](https://github.com/vive-code-lang/vive/commit/10695db637958eaa0206ca57562bcb9eafee6087) contains the checked fixture and observer. Core’s Lean 4.19 compiler, runtime and CRC procedure have the same Git objects at the prepared Linux issuer revision `5178822ac`. The M5 and Linux issuers produced byte-identical C for both public procedures. On the dedicated Intel Xeon Platinum 8573C we used Ubuntu Clang 18.1.3, glibc 2.39 and kernel 6.2.0-1019-azure. Both modes had the same Linux affinity, CPUs 16 and 18 on separate physical cores of one NUMA node. On Apple M5 Max, Apple Clang 21.0.0 and macOS 26.7.3 used ordinary OS scheduling. Both downstream builds used `-O2 -std=c11 -pthread`.

```sh
study=benchmarks/studies/core/scoped_history/records/joined
python3 "$study/scalar.py" --blocks 21 --seed 20261115 --output /tmp/scalar-a.json
python3 "$study/scalar.py" --blocks 21 --seed 15062026 --output /tmp/scalar-b.json
python3 scripts/artifacts.py restore scalar-pair-runtime --from release
e=.research-cache/evidence/pattern-in-scope/scalar-pair-runtime-20261115
python3 "$study/scalar.py" --read "$e/xeon-20261115.json"
```

For the Linux comparison, prefix the two timing commands with `taskset -c 16,18` or select an available pair of physical cores. Each timed process warms every shape once, then randomizes the shape order and serial/joined order within each block. Its monotonic clock encloses only repeated calls to the published ABI and result consumption. The independent zlib oracle checks both words and the accumulated digest over four pairs of starting states outside that clock. The one-active-worker controls ran separately after the paired schedule, with the right worker given zero iterations.

Each host used a separately instrumented build for both schedules. All 80 joined checks across the two hosts observed a successful create, entry on a different physical thread and the matching successful join. Each of the 80 serial checks observed zero of all three. The timed builds used the original pthread functions. The four private receipts retain every pair, single-worker control and instrumentation result. Both Xeon producer commands and the second M5 producer exited 0. The first M5 run saved its complete observations, then its reader divided by an empty serial block’s zero duration and exited 1. The corrected reader reproduced all four saved outputs. [Native observer](../../studies/core/scoped_history/records/joined/scalar_time.c) · [Study driver](../../studies/core/scoped_history/records/joined/scalar.py)

**Compile time was outside the runtime clock.** Per-root Core export across both builds took 9.3–11.1 ms on Xeon and 16.6–18.9 ms on M5. Downstream C compilation took 38.5–41.4 ms and 62.9–78.7 ms respectively. The two builds provide individual preparation costs. Rebuild time was unmeasured.
