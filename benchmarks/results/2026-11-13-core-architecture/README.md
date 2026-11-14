# Core compiler architecture measurements

Apple M5 Max, Apple clang version 21.0.0, arm64. The comparison starts at [df5f4c13a](https://github.com/vive-code-lang/vive/commit/df5f4c13ae6b922634c1681eca84e3fc6b262cd4) and ends at [7274efb3a](https://github.com/vive-code-lang/vive/commit/7274efb3a762bd3f6efa370700822d7efcf74097).

## Warm compiler time

Times are median milliseconds per export across 16 paired blocks. Each process repeatedly loaded the identical source, elaborated its declarations, admitted the Core program and rendered C. The total includes all four stages. The checked-to-C clock measures optimization and rendering before Clang. Arms alternated first position between blocks, and workload order was shuffled within each block. [Stage clock](../2026-11-03-checked-ssa/ExportClock.lean)

| Workload | Admission before | Admission after | Checked to C before | Checked to C after | Total before | Total after |
|---|---:|---:|---:|---:|---:|---:|
| Reused-slot four-byte read | 0.028 | 0.029 | 0.040 | 0.048 | 0.115 | 0.124 |
| FFmpeg PNG row | 1.533 | 1.608 | 2.052 | 2.220 | 4.426 | 4.685 |
| DefraDB ranker | 0.546 | 0.579 | 1.562 | 1.866 | 2.333 | 2.678 |
| Stdlib CRC32 | 0.081 | 0.090 | 2.329 | 2.420 | 2.612 | 2.718 |
| Eight-bit transpose band | 0.299 | 0.303 | 0.237 | 0.240 | 0.725 | 0.732 |
| Paired-position traversal | 0.251 | 0.273 | 0.362 | 0.380 | 0.806 | 0.851 |

The ranker paid the largest absolute checked-to-C increase. In a four-second sample of repeated ranker exports, difference analysis appeared in 241 baseline stacks and 500 candidate stacks. The candidate spent 199 of those samples renaming facts. These are inclusive CPU stack samples from the implementation at `f9e033f9c`. Two additional certifying implementations precomputed parallel assignments, one eagerly and one on demand. Neither consistently recovered ranker export time. The production solver uses the existing SSA rows and transports facts directly.

## Rebuild after a private helper edit

For 24 edits per compiler, alternating the bonus changed the observed winning index. Each build admitted only `field_bonus`, rebuilt one native object and relinked. Median command wall time was **223.46 → 225.23 ms**. Median package admission inside the command was **30.99 → 30.57 ms**. Each compiler used its own shipping driver and warmed cache. [Package study](../../studies/core/compiler_exports/package_boundaries.py)

## Native runtime

Times are median nanoseconds per read or ranking decision at `-O3` without ThinLTO. Two seeds and twelve paired blocks per seed produced 24 samples per arm. Read samples issued eight million calls. Rank samples made 500,000 decisions. The independent bounds oracle checked both outcomes and the output sentinel on refusal for all 99 span/index pairs, for both spellings and both compilers.

| Native workload | Before | After |
|---|---:|---:|
| Direct package read | 2.95 | 2.37 |
| Guarded package read | 2.37 | 2.36 |
| Two-field ranking | 16.18 | 16.11 |
| Sixteen-field ranking | 105.32 | 104.06 |
| Four-byte read with a separate gap | 1.94 | 1.94 |
| Four-byte read reusing the length slot | 1.94 | 1.94 |

The package reader copies its loaded value and jumps to its success return. The new summary lets a separately compiled consumer lower the same read locally. Reusing the length slot now also proves the four-byte bound in Core. Clang produced byte-identical assembly for the standalone bounds reproducer. PNG, ranker, CRC32, transpose and paired-position controls produced byte-identical C and assembly. Timings of identical code capture run-to-run variation.

## Reproduction

The archive contains raw block samples, workload conditions, both small source reproducers, the independent bounds oracle and the native guard clock. Restore it with `python3 scripts/artifacts.py restore core-architecture-20261113 --from release`. Build `ExportClock.lean` and the shipping commands at each producing revision. Run the retained `compare.py WORK build` and `compare.py WORK time` from the implementation checkout, with the baseline commands in `WORK/before` and the stage clocks in `WORK/before` and `WORK/after`. Then run `guard-clock.py WORK` against the generated C. The package comparison uses the following command. [Raw evidence](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/core-architecture-20261113.tar.gz)

```sh
python3 benchmarks/studies/core/compiler_exports/package_boundaries.py \
  --compare df5f4c13ae6b922634c1681eca84e3fc6b262cd4 /path/to/before/packageCore \
  --work /tmp/vive-package-comparison --seeds 9281 20261112 --blocks 12 \
  --calls 8000000 --decisions 500000
```
