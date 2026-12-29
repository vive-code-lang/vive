# Vive performance suite

Use a native case to time one operation on the same inputs in Vive, C++ and Rust. Use a [study](studies/README.md) when the question involves building a program, allocating memory, serving requests or editing source. Each study defines its own checks and timing boundaries.

## Time one operation

Run the examples from the repository root in the same shell. Use Python 3.11+, [Core's pinned Lean toolchain](../core/README.md#try-it), Clang, clang++ and rustc. If Lake is outside your `PATH`, set `VIVE_BENCH_LAKE` to the path of its `lake` executable. The native builds use the host's Clang and Rust tools.

<!-- vive:run -->
```sh
bench_dir=$(mktemp -d)
./benchmarks/bench list opt-byte-range-sum
./benchmarks/bench check opt-byte-range-sum --out "$bench_dir/build"
./benchmarks/bench run opt-byte-range-sum --built "$bench_dir/build" --out "$bench_dir/timing"
```

One call sums 128 bytes of a borrowed buffer. The harness checks sums at eight starting offsets against an independent loop. It also passes an invalid range and checks that the call refuses it and preserves the output word. A successful `check` prints `checked after, cpp, rust` and saves `verification.json`. Here `after` is the Vive compiler from this checkout. [Case definition](cases/core/optimizer/opt_byte_sum/case.toml) · [Harness](cases/core/optimizer/opt_byte_sum/workload.cpp)

The `run` table reports median time in ns/byte for each implementation. Its `after/cpp` and `after/rust` columns give the median **paired time ratio** and a 95% interval. For example, an `after/cpp` ratio of 0.80 means Vive took 20% less time per operation than C++ on the paired samples. Each block uses one input seed and call count across all implementations. The runner rotates their order and compares their checksums. For this byte sum, the clock covers the driver loop, native calls and accumulation of the checksum. Compilation, input generation and preflight checks finish before the timer starts. [Sampling and statistics](measure.py)

## Choose cases

| Command | Selection |
| --- | --- |
| `./benchmarks/bench list` | The default cases from the [suite manifest](suite.toml), with the unit and amount of work per call. |
| `./benchmarks/bench list --area stdlib` | The default library cases. Repeat `--area` to include another area. |
| `./benchmarks/bench list 'defradb-docid-*'` | Every matching shape in the [case catalog](cases/README.md), including the equal-ID comparison outside the default suite. |
| `./benchmarks/bench list '*'` | All selectable native cases. Add `--representative` for the first matching shape of each kernel. |

Pass the same names, quoted patterns or area flags to `check`, `run` or `prepare`. A pattern combined with `--area` searches that area's default cases. With no selection arguments, the runner uses the default suite. For `--built` or `--prepared`, the selection is limited to cases saved in that directory.

## Application sources

The [native cases](cases/README.md) run directly from this checkout. Each case lists its Vive entry and any provider substitutions in `case.toml`. With a compiler wheel, preparation needs neither Lake nor an application download.

```sh
./benchmarks/bench check --area ffmpeg --area defradb --out "$bench_dir/applications"
```

The [media inputs](cases/ports/ffmpeg/source/) and [DefraDB inputs](cases/ports/defradb/source/) retain the upstream paths beneath [`ports/ffmpeg` at b48c52d153](https://github.com/vive-code-lang/vive/tree/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg) and [`ports/defradb` at 2003d64697](https://github.com/vive-code-lang/defradb/tree/2003d646972e561ca0f04167f3d849affe341455/ports/defradb). The media cases share [PCM, PNG and planar color workers](../core/tests/fixtures/media/README.md) with the Core tests. The native SHA profiles select the corresponding block provider and grant assembly access to its standard module.

The [byte-lane](cases/core/optimizer/checked_byte_lanes/combine.vive) and [Sobel](cases/ports/ffmpeg/video/sobel_rows/rows.vive) inputs retain the measured instructions from the [two-view addition](studies/core/checked_lanes/fixtures/byte/multiview.vive) and [frame filter](studies/ffmpeg/sobel_frames/rows.vive) studies. See the [license guide](../docs/licensing.md) and [FFmpeg license](../docs/third-party/ffmpeg-8.1.1/COPYING.LGPLv2.1).

The prepared manifest identifies the measured sources by `suite_revision`, `workload_dirty` and each kernel’s `source`. For these application cases, `applications` also records the original repository and `origin_revision`. A prepared directory can run offline on another host.

### Fetch application inputs

Some historical studies read the full archived trees. For those studies, `./benchmarks/bench inputs ffmpeg defradb` fetches the [pinned subtrees](inputs.py) into `ports/`. You can select either project. If a local edit conflicts with an update, move the edited directory aside before retrying.

## Compare alternatives

To measure the effect of Vive's loop lowering on the byte sum, export the same source twice. The `before` export uses the default compiler passes, and the `after` export disables loop lowering. Clang compiles both generated C files with the same host flags. The two exports share one compiler build. For a revision comparison, pass `--before BASELINE --after CANDIDATE` with the two checkout paths and omit `--after-without loop-lowering`. The runner takes the workload from the checkout where you invoke it and the compiler and runtime from each selected revision. [Optimizer guide](../core/tools/optimizer.md)

```sh
./benchmarks/bench prepare opt-byte-range-sum --before . --after-without loop-lowering --out "$bench_dir/portable"
./benchmarks/bench check opt-byte-range-sum --prepared "$bench_dir/portable" --out "$bench_dir/ablation"
./benchmarks/bench run opt-byte-range-sum --built "$bench_dir/ablation" --seed 101 --out "$bench_dir/seed-101"
./benchmarks/bench run opt-byte-range-sum --built "$bench_dir/ablation" --seed 202 --out "$bench_dir/seed-202"
./benchmarks/bench compare "$bench_dir/seed-101/results.json" "$bench_dir/seed-202/results.json" --baseline before --minimum-effect 0.05
```

`compare` takes the cases common to all supplied reports. For this example, **slower** means disabling the pass costs at least a factor of 1.05 in each run, with both intervals entirely above 1. **Faster** requires each median ratio to be at most 1/1.05 and both intervals below 1. **Mixed** means runs qualify in opposite directions. **Unresolved** covers the remaining results. Use `--baseline cpp` or `--baseline rust` to compare languages. [Classification rules](comparison.py)

To compare installed wheels, pass the Python executable from each trusted environment.
Either side can also be a source checkout.

```sh
./benchmarks/bench run opt-byte-range-sum --before /path/to/baseline/bin/python --after /path/to/candidate/bin/python --out "$bench_dir/wheels"
```

The compiler and runtime come from each installation. Both compile the same workload and its explicit source imports. The report records the full wheel version, including any development build ID. A development wheel's revision names its base commit. Wheel comparisons skip the compiler build. Some historical workload generators still need Lean.

To compare compiler and library changes together, add `--compiler-stdlib` when preparing a fresh build. Each arm selects its own standard library for sources and imports under `core/std`, including native providers. An explicit provider choice in the case still takes precedence. Workload generators run once. The manifest records `stdlib_source: compiler` for each arm. Without the option, explicit imports continue to use the workload checkout.

```sh
./benchmarks/bench check 'crc32-*' --compiler-stdlib --before /path/to/old/bin/python --after /path/to/new/bin/python --out "$bench_dir/paired"
```

The default screen uses eight blocks and targets 1 ms for the fastest implementation in each sample. Increase `--blocks` or `--sample-ms` when variation obscures the effect. On Linux, `--cpu` selects a logical CPU. To compare two hosts, copy the directory from `prepare` and compile it on each host with `--prepared`. Use `--built` for repeats with the same local products. Regenerate the portable inputs after changing a compiler, source or fixture. Recompile when changing native tools or flags.

Use `--jobs N` to set build parallelism. [Preparation](build.py) exports kernels in parallel. The [native build](native_build.py) compiles independent objects in parallel even for a single kernel, then links the driver and libraries. All build jobs finish before sampling starts.

### Compare different source revisions

Use separate suite checkouts when the compilers require different source
editions. Use each wheel with its matching source checkout.

```sh
python3 -m benchmarks.paired \
  --before "$baseline_tree" "$baseline_env/bin/python" \
  --after "$candidate_tree" "$candidate_env/bin/python" \
  --out "$bench_dir/revisions"
```

Each arm runs its own `bench prepare` with the installed compiler, standard
library and runtime. A case must have the same name, kernel, input shape and
units of work on both sides. The current runner compiles the two Vive exports
with their respective runtimes using the candidate’s driver, workloads, providers
and C++ and Rust controls. It checks all four arms before timing and compares
their outputs in every paired block. The native intervals follow each
workload’s sample boundary. Export, compilation and driver startup happen
outside the timed interval. The ratios include changes to the compiler,
library and Vive source together.

The default uses the maintained suite, seeds 101 and 202, 15 blocks per
seed and a 5 ms target for the fastest arm. Pass case names or patterns to
select a subset or `'*'` for the entire catalog. Use `--blocks`,
`--sample-ms` and repeated `--seed` options to change the sampling plan.

A fifth arm, `after_repeat`, loads the same candidate library in a second
driver. In 15 blocks, each arm runs in every position three times per seed.
`comparison.tsv` shows the paired ratios and intervals by case and seed.
`noise.tsv` shows the same comparison for the two identical candidate arms.
Each `seed-*.json` retains the sample times, checksums, ratios, host and
toolchains. `before.json` and `after.json` record the separate suite,
application and compiler revisions. `verification.json` retains the
correctness results. The native build is temporary.

Use `--worker-code` to keep `worker-code.json` after the build is removed.
It records SHA-256 digests of each worker's generated C and its unlinked
text section. Matching text does not establish matching relocations,
providers, runtime code or final addresses. Use `--placement CASE` for an
exact case in the comparison to replay the same samples on the same host
after timing. Repeat the option for more cases. The replay checks both link
orders at natural alignment and at offsets 0 and 48 modulo 128. See
`placement/comparison.tsv` and `placement/placement.json` for ratios,
checksums and actual addresses. Only select workers supported by the
[placement study](#compare-function-placement).

To compare with draft 491, use the pristine `909abda2` checkout and its wheel
for the baseline. In that checkout alone, run `./benchmarks/bench inputs ffmpeg defradb`
and link `core/.lake/build/bin/surfaceCompiler` to the baseline environment’s
`bin/vive` for the AV1 generator. The [wheel workflow](../.github/workflows/compare.yml)
prepares this baseline when you select draft sources.

### Compare function placement

Use the two checked wheel installations and source trees from the paired
comparison above. Prepare the same pinned inputs when using draft 491.
The [placement study](placement.py) repeats padded byte and 16-bit
table lookups and unaligned signed integer to float conversion on both
hosts. On macOS it also runs
ordered set and map retention with all, none and half of the residents
kept, both stored DocID workers and the empty owned hash map. On Linux it
also checks a [single record cut off after its first field](studies/core/scoped_history/records/README.md)
(`core-record-root-partial-1-early`), checked byte addition, H.264 NAL
parsing, the packet FIFO and the four head positions and four phases of
the wrapping queue.

```sh
python3 -m benchmarks.placement \
  --before "$baseline_tree" "$baseline_env/bin/python" \
  --after "$candidate_tree" "$candidate_env/bin/python" \
  --out "$results/placement"
```

The study first runs the ordinary paired comparison. For each kernel it
links both Vive workers into one library in forward and reverse object
order. Each worker has a copy with its original function spacing and
eight copies in which every named function starts at the same offset
modulo 128 bytes. Offsets run from 0 to 112 in steps of 16. The assembler
holds the distances between functions fixed as the offset changes.
The script checks the original object text against the first copy and
the translated object text across the eight offsets. Linking can still
change relocation values. The joint image uses a single copy of each
byte-identical workload provider, including any operation clock. This
requires workers and providers without imports from the out-of-line
wheel runtime. Each worker uses its wheel's runtime headers.

One driver process per case, seed and link order replays the calibrated
call count and input seeds from the ordinary run. Each block rotates
shuffled placements and calls each arm twice at its loaded address.
Every call must match the block's ordinary checksum. The workload's
original clock measures each sample.

`placement.json` records compiler and suite revisions, ordinary controls,
object text sizes, loaded function addresses, direct backward branch
targets, orders, elapsed times and the common checksum. The offsets match
function entries. Internal branch positions depend on each worker's
instructions. `comparison.tsv` reports medians and 95% sign-test intervals
within each case, seed, link order and position. Each arm's duration is
the geometric mean of its two samples in the block. Repeat ratios
describe variation at one address. Ratios against offset zero compare
locations of the same worker.

The full study uses seeds 101 and 202 and 15 blocks per seed. A local
`--smoke` run uses seed 101, four blocks, a 0.2 ms calibration target
and the natural, 0 and 48 placements. Each kernel has a `-before.txt` and an `-after.txt` file with the
disassembled object code. Compare these files when a ratio stays high at
every offset. Builds are temporary. The output contains no binaries or
local file paths.

### Measure an isolated library edit

Use [the library study](studies/core/stdlib_variants/README.md) to test
B-tree, byte lookup, hash map and SHA-1 edits with one installed compiler.
It compares each edit to the stock library at matched function offsets.

## Check and diagnose

```sh
./benchmarks/bench report "$bench_dir/seed-101/results.json" --rank before
./benchmarks/bench diagnose opt-byte-range-sum --out "$bench_dir/seed-101"
./benchmarks/bench replay opt-byte-range-sum --built "$bench_dir/seed-101" --arm after --calls 1 --seed 101
```

- `report` ranks cases by their paired ratio to the named baseline, largest first. The runner saves each completed case under `samples/` and exits with an error if a case fails. Look for `failures` in `verification.json` after `check` or `results.json` after `run`. If a driver fails during shutdown, every case it handled fails even if it already reported matching checksums.
- `diagnose` reads `build.json`, prints the source and compile-command paths, and writes disassembly under `diagnostics/`. For a two-revision build or pass comparison, inspect `generated-c.diff` and `assembly.diff` there. To repeat the build, start with the commands in `native/runtime-commands.json`. They build the runtime for each Vive arm and the shared driver object for each C++ standard. Each kernel's `commands.json` links its workload with the driver and builds its libraries. Keep the original prepared and native directories in place.
- The example `replay` makes a single call and prints its elapsed time and checksum. To reproduce a timed block's inputs, read `calls_per_sample` and that block's `samples[i].seed` from `samples/opt-byte-range-sum.json`, then pass those values as `--calls` and `--seed`. The top-level seed chooses the sequence of block seeds.

## Scoped studies

<!-- vive:run -->
```sh
./benchmarks/bench study
./benchmarks/bench study --area defradb
./benchmarks/bench study durable-kv -- --help
```

The launcher lists each study's purpose and forwards arguments after `--` to its driver. Read the [study guide](studies/README.md) for prerequisites and outputs. The [durable KV study](studies/durable_kv/README.md) measures requests and journal recovery against C++ and Rust services. The [KV authoring study](studies/kv_authoring/README.md) measures the work of adding compare-and-set to the service. Its offline checks exercise the task controls, and live trials count provider tokens through repair and review.

## Maintain and recover

Follow the [microbenchmark policy](POLICY.md) to select inputs, define the clock and publish evidence. Update the case definition and its guide with the implementation. The [suite manifest](suite.toml) owns the default selection. Run `make test-bench-unit PYTHON=python3` for runner logic and `make test-bench-integration PYTHON=python3` for compiler and process integration. [Documentation standard](../docs/documentation.md)

## Historical performance evidence

Run `./benchmarks/bench coverage opt-byte-range-sum --details` to find related experiments and their original selectors. The [earlier catalog](https://github.com/vive-code-lang/vive/tree/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks) at `ffe98f2425` retains the [operation history](https://github.com/vive-code-lang/vive/blob/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/HISTORY.md), [source index](https://github.com/vive-code-lang/vive/tree/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/coverage), [compiler comparisons](https://github.com/vive-code-lang/vive/blob/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/results/2026-11-02-history/README.md) and [raw measurements](https://github.com/vive-code-lang/vive/tree/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks/results/2026-11-02-history/measurements). Run retired commands from their recorded revision.

For worked examples, read the [two-seed native comparison](results/2026-11-02-curated/README.md), [KV and FFmpeg comparison](results/2026-11-22-cpu/README.md), or [Benchmarks Game loop comparison](results/2026-11-22-word-and-record-loops/README.md) and its [storage and inlining baseline](results/2026-11-21-benchmarks-game/README.md). Each report identifies the source and hardware used. If the report references archived raw outputs, follow the [artifact restoration guide](../docs/artifacts/README.md#restore-evidence).
