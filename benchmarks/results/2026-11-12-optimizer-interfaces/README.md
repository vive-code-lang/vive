# Core optimizer interface migration

A direct read from an independently compiled accessor went from 3.17 to 2.53 ns on an Apple M5 Max. Across a bodyless package boundary, the caller can issue the exact read, branch to its own refusal path and prove bounds locally. The guarded caller already proved its bounds. Removing the optional summary retained the ordinary call. A changing accessor incremented a counter, produced a value on the first call and refused on the second. The source and packed clients both observed the increment on refusal. The host getter tests also passed through checked execution and the native C and Rust interfaces. [Implementation](https://github.com/vive-code-lang/vive/commit/b58de0af939140eaca9dbd990cce8a334c1a2637) · [Package fixture](../../../core/tests/integration/packages/check.py)

| Runtime, median ns/call | Before | After |
| --- | ---: | ---: |
| Direct four-byte read | 3.165 | 2.534 |
| Guarded four-byte read | 2.514 | 2.543 |
| Rank two fields | 17.707 | 17.392 |
| Rank sixteen fields | 110.002 | 111.114 |

| Compile or rebuild, median ms | Before | After |
| --- | ---: | ---: |
| PNG row, checked graph through emitted C | 2.913 | 3.049 |
| PNG, five public roots in one exporter process | 35.335 | 34.581 |
| Private ranker helper edit through linked library | 451.76 | 470.06 |

All five PNG C files were byte-identical. The warm-row clock increased by 0.136 ms across 24 paired samples of 16 exports each. The five-root clock includes process startup, source admission and writing the units. Each helper edit rechecked one procedure, rebuilt one object and changed the winning index. Its wall-time median increased 4%. The paired median difference changed sign between the two seeds. Driver and checking medians were 222.43 to 220.47 ms and 36.34 to 36.25 ms respectively. The data do not resolve a repeatable rebuild improvement. A separate accessor endianness edit invalidated the direct client as well as the guarded client and provider because both clients now embed the read. [Warm export clock](../2026-11-03-checked-ssa/ExportClock.lean) · [Package benchmark](../../studies/core/compiler_exports/package_boundaries.py)

The fixed-record differential compared each issuer against the frozen expected observations on 51,000 scalar frames, 6,000 linked calls and 640 thread launch attempts. The loop qualification also covered alternate feedback masks, reconstructed scratch, nonlinear arithmetic and byte-dependent refusals. All 18 frozen Surface CRC cases matched Reference and native in both lowering modes. [Record differential](../../studies/core/scoped_history/records/frames.py) · [Fold qualification](../../../core/tests/integration/loop_qualification/linear_fold.py)

Apple Clang 21.0.0 built the package workers at `-O3` without ThinLTO. The comparison uses `edc7d1de5` and the optimizer implementation at `b58de0af9`. Run the package study with a retained baseline `packageCore` executable. The archive contains the samples, checks and warm PNG conditions. [Raw evidence](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/optimizer-interfaces-20261112.tar.gz)

```sh
python3 benchmarks/studies/core/compiler_exports/package_boundaries.py \
  --compare edc7d1de55b56ef09ebbe1dd1ee4298a12fac9e7 /path/to/before/packageCore \
  --work /tmp/vive-package-interfaces --seeds 9281 20261112 --blocks 12 \
  --calls 8000000 --decisions 500000
python3 scripts/artifacts.py restore optimizer-interfaces --from release
```
