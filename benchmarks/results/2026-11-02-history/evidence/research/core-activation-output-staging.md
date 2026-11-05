# Scalar output staging in the recursive Core export

The checked recursive worker returns `5` at depth zero. Both Vive issuers render an export wrapper that passes a private local to the worker and copies its value into the public result after success. In the post-unification compiler, `Native/HostABI.lean` creates that local for the vacant scalar output and renders the success-path store. The two diagnostic units change only the emitted public entry. One passes the public output pointer directly to the same worker. The other returns its known empty answer at the entry and uses the stock worker at populated depths.

On a reserved M5, each seed used 12 shuffled blocks at all six depths with the original C++ and Rust sources, the two Vive issuers, and both diagnostic units. The normal driver checked the entire result and returned failure state before reporting time.

| Zero-depth call | Seed 4107, ns | Seed 7112026, ns | Xeon guest instructions per call |
|---|---:|---:|---:|
| Vive before | 1.604 | 1.492 | 35 |
| Vive after | 1.598 | 1.486 | 35 |
| Clang C++ | 0.928 | 0.726 | 26 |
| Rust | 1.575 | 1.431 | 35 |
| Vive with direct output | 1.017 | 0.941 | 24 |
| Vive with a direct empty branch | 0.962 | 0.792 | 18 |

The instruction count is the difference between marked batches of 128 and 256 complete calls, divided by 128. It includes the common caller loop. The ordinary compiler sources and the C++ and Rust controls are the same as in the six native activation-frame cases. Both diagnostic units preserve the public sentinel on failure and match the stock status, result, allocations and releases at all 45 allocation-failure positions through depth eight on both hosts.

The M5 post/pre ratios were 1.006 and 1.000. Direct output was 1.553× and 1.581× faster than stock post, and the explicit zero-depth branch was 1.659× and 1.912× faster. The general lowering opportunity is to forward outputs whose checked writes occur only on success, provided that aliasing preserves the public failure behavior. The constant branch demonstrates the cost of this specific empty path.

Use `./benchmarks/bench study core-activation-output-staging -- --built /tmp/activation-build --full --blocks 12 --seeds 4107 7112026`. Add `--counter` on Linux to collect the marked instruction counts. [Raw comparisons](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/research/core-activation-output-staging.json.gz)

The two final Xeon seeds and both M5 seeds each use 12 paired blocks. The zero-depth output-array cost is tracked in [issue #205](https://github.com/vive-code-lang/vive/issues/205).

The normal Linux launcher also reproduced the 45 allocation-failure positions and all six marked instruction slopes with system Clang 18. The two-block smoke and its exact checks are in `core-activation-output-staging-cli.json.gz`.
