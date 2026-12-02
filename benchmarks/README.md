# Vive performance suite

Use the suite to compare the same workload across Vive revisions and independent C++ and Rust controls. The maintained selection in [suite.toml](suite.toml) currently contains 42 native cases across 28 workloads: eight Core, 19 standard-library, one Surface, seven FFmpeg and seven DefraDB cases. The default is the curated selection. `./benchmarks/bench list '*'` lists all 118 explicitly selectable native catalog shapes, including cases outside the default. These are native timing cases, not a compile-time workload count. The launcher, not historical result counts, is the current selection authority.

```sh
./benchmarks/bench list
./benchmarks/bench list --area stdlib
./benchmarks/bench run CASE --out /tmp/vive-bench
./benchmarks/bench run CASE --built /tmp/vive-bench --out /tmp/vive-repeat
```

The first run builds the Core compiler and native products as needed. Use a full checkout with Python 3.11+, Lake, Clang, clang++ and rustc. Select a Lean toolchain with `--lake` when necessary. `--built DIR` reuses products on the same host; rebuild after changing source, compiler, fixtures or flags.

The [production Surface lift study](studies/core/surface_lift/README.md) compares authored source, caller runtime, compiler and rebuild cost on matched Core and Surface programs.

## Compare alternatives

```sh
./benchmarks/bench run CASE --before /path/to/before --after /path/to/after --out /tmp/vive-run
./benchmarks/bench run CASE --before . --after . --after-without PASS --out /tmp/vive-ablation
./benchmarks/bench compare /tmp/vive-run/results.json /tmp/vive-repeat/results.json --baseline before --minimum-effect 0.05
```

Both Vive arms receive the same workload and inputs, with each revision's runtime. The ablation command disables one optimizer pass in the after arm; see the [optimizer guide](../core/tools/optimizer.md). Choose `cpp` or `rust` as baseline for language comparisons. Report hosts and toolchains separately. Adjust `--blocks`, `--sample-ms` and `--seed` when the question requires more precision; Linux `--cpu` pins the timed driver.

## Check and diagnose

```sh
./benchmarks/bench check CASE --built /tmp/vive-run --out /tmp/vive-check
./benchmarks/bench report /tmp/vive-run/results.json --rank before --limit 8
./benchmarks/bench diagnose CASE --out /tmp/vive-run
./benchmarks/bench replay CASE --built /tmp/vive-run --arm after --calls 1 --seed 20261102
```

`check` saves independent correctness witnesses and failures. `diagnose` locates generated C, assembly and build commands. For an exact replay, use the saved observation's arm, seed and call count. `prepare --out DIR` followed by `run --prepared DIR` separates source emission from native compilation and execution.

## Scoped studies

The maintained selection also exposes studies with compiler, allocation, application or functional boundaries. List them and inspect each entry's own options:

```sh
./benchmarks/bench study
./benchmarks/bench study --area defradb
./benchmarks/bench study STUDY -- --help
```

The [Benchmarks Game examples](../examples/benchmarks-game/README.md) cover ten native Vive programs. Run `./benchmarks/bench study benchmarks-game` for small offline checks. Add `-- --compare --official --full` to check published samples and measure Vive alongside Clang C++ and Rust at the full input sizes. See the [M5 and Xeon results](results/2026-11-22-word-and-record-loops/README.md) and the [earlier storage and inlining study](results/2026-11-21-benchmarks-game/README.md).

The [durable KV study](studies/durable_kv/README.md) compares a native Vive service with Clang C++ and Rust on the same wire and journal formats. See the [M5 and Xeon results](results/2026-11-22-cpu/README.md) for server latency, build time, memory and FFmpeg throughput.

The [KV authoring study](studies/kv_authoring/README.md) compares one and two authors adding durable compare-and-set to the Vive and Rust servers. Run `./benchmarks/bench study kv-authoring -- --out /tmp/kv-controls` for offline controls. A live trial counts all provider tokens, including repairs and independent review.

Study preparation may build pinned SDKs, native libraries or complete servers. The [DefraDB study guide](studies/defradb/README.md), [range planner](studies/core/range_planning/README.md), [slice-copy study](studies/stdlib/scalar_slice_copy/README.md) and [Sobel graph](studies/ffmpeg/sobel_graphs/README.md) describe their distinct boundaries. Historical study selectors may require their original direct driver or frozen checkout; search with `coverage QUERY --details`.

## Maintain and recover

Keep native inputs, workload code and independent controls under `cases/`. Put observers with a different process boundary under `studies/`. `catalog.py` reads case definitions, `suite.toml` selects workloads, `build.py` prepares products and `measure.py` pairs observations. A case's optional `[native]` table declares module substitutions, instruction grants and comparison sources; generated `-native` shapes retain the portable inputs, checks and units.

Follow the [benchmark policy](POLICY.md). `make test-bench-unit PYTHON=python3` exercises selection, accounting and statistics; `make test-bench-integration` uses real compilers and processes. See [historical performance evidence](#historical-performance-evidence) for frozen comparisons and `python3 scripts/artifacts.py restore benchmarks core studies` for archived raw evidence. The [artifact guide](../docs/artifacts/README.md) explains retention.

## Historical performance evidence

The earlier research catalog recorded 1,269 study selectors and 2,113 native inputs. Its full source, original recipes and evidence remain available at revision `ffe98f2425b0adddb0297842b127ad5673c5f71c`.

- Browse the original operation-by-operation [history](https://github.com/vive-code-lang/vive/blob/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/HISTORY.md) and [source index](https://github.com/vive-code-lang/vive/tree/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/coverage).
- Read the earlier [pre- and post-unification comparisons](https://github.com/vive-code-lang/vive/blob/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/results/2026-11-02-history/README.md) and [native measurement files](https://github.com/vive-code-lang/vive/tree/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/results/2026-11-02-history/measurements).
- Use `./benchmarks/bench coverage QUERY --details` to find a retained source record. Run retired commands from the [original benchmark checkout](https://github.com/vive-code-lang/vive/tree/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks).
