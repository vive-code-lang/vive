# Private helper placement on M5 Max

Core now emits a private worker with its sole concrete caller. On the DefraDB ranker, Clang folded three private helpers into the scoring worker at ordinary `-O3`. Five native objects became two, and the five internal call sites became one call from the public host wrapper. The linked library shrank from 17,208 to 16,872 bytes. [Package planner](../../../core/Vive/Compiler/Package/Native.lean) · [Ranker source](https://github.com/vive-code-lang/vive/blob/c1a0df675290ca71c4316ddfd4e8d7f04114d58b/ports/defradb/index_ranker/rank.vive)

## Runtime without ThinLTO

Medians are nanoseconds per decision or read. The last column is the median percentage change within paired blocks. Both compilers used the same workload, host ABI and Apple Clang 21.0.0 on arm64 macOS 26.7.2.

| Workload | Before, ns | After, ns | Paired time change |
| --- | ---: | ---: | ---: |
| Rank 2 indexes | 22.07 | 17.08 | −23.4% |
| Rank 16 indexes | 146.23 | 108.01 | −26.3% |
| Direct four-byte read | 3.028 | 3.023 | +0.3% |
| Guarded four-byte read | 2.439 | 2.426 | +0.1% |

Both ranker workloads ran faster in all 30 paired blocks. The reader packages share a public library and a concrete generic worker. Their six object boundaries and linked instructions matched across revisions. Both ranker builds also matched all 108 retained status and output observations, including truncated input. [Workloads and original observations](README.md)

## Rebuild after a private helper edit

The edit changes the equality weight in `field_bonus` between five and three. A prepared equality index competes against a membership index of weight four, so the winner changes on every edit. The clock starts at CLI launch and stops when the linked library is published. Each compiler used its own package driver, runtime headers and warm cache. The witness loads the new library outside the timer.

| Rebuild measure | Before | After |
| --- | ---: | ---: |
| Edit to published library, median | 342.25 ms | 365.35 ms |
| Package driver, median | 158.21 ms | 180.42 ms |
| Through package admission, median | 31.66 ms | 31.08 ms |
| Procedures checked per edit | 1 | 1 |
| Native objects rebuilt per edit | 1 | 1 |
| Rebuilt object | `field_bonus` | `rank_select` with its helpers |

The paired median rebuild cost rose **22.35 ms (6.5%)**. The middle half of paired increases ran from 12.97 to 29.40 ms. Both seeds gave increases near 22 ms. The Clang input for the affected object grew from 4,879 to 17,118 bytes. Compiling those emitted units alone took 33.22 and 51.98 ms respectively, a paired increase of 18.83 ms. This separate clock includes Clang startup and excludes Core and linking.

The package integration fixture also edits a helper after it gains a second caller. Only the shared helper's object rebuilds, and both callers observe the new value. The fixture packs two independent consumers that reach different subsets of one dependency and runs the combined library. [Integration fixture](../../../core/tests/integration/packages/check.py) · [Archive ownership](../../../core/design/packages.md)

## Replay

The baseline was `2db4181c0dfced7e2242d3550a33157bb03ce02c` and the measured checkout was `c1a0df675290ca71c4316ddfd4e8d7f04114d58b`. Build `packageCore` at the baseline and retain the executable. Build the measured revision normally. The study obtains the matching baseline CLI and headers from Git. It runs 15 shuffled blocks per seed, eight million reads per sample and 500,000 decisions per ranker sample. Runtime samples finish before the edit clocks begin. [Study driver](../../studies/core/compiler_exports/package_boundaries.py)

```sh
MACOSX_DEPLOYMENT_TARGET=14.0 CC=/usr/bin/clang CXX=/usr/bin/clang++ \
  python3 benchmarks/studies/core/compiler_exports/package_boundaries.py \
  --compare 2db4181c0dfced7e2242d3550a33157bb03ce02c /tmp/before-packageCore \
  --work /tmp/vive-private-workers --seeds 9281 20261106 --blocks 15 \
  --calls 8000000 --decisions 500000
python3 scripts/artifacts.py restore core-private-helpers-m5 --from release
```

The evidence contains 240 runtime samples, 60 warm rebuilds, 60 standalone Clang samples, the emitted-unit inventory and linked disassembly. To repeat the standalone clock, compile the files named in `native-compile.json` with `clang -O3 -std=c11 -fPIC -I <revision>/core/runtime -c FILE -o OBJECT`. [Evidence catalog](../../../docs/artifacts/catalog.json)
