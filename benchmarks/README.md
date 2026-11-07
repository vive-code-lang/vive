# Vive performance suite

Historical raw samples can be restored by group with `python3 scripts/artifacts.py restore benchmarks core studies`. [Evidence storage](../docs/artifacts/README.md)

To measure an optimizer decision on one compiler revision, run
`./benchmarks/bench run CASE --before . --after . --after-without PASS`.
The before arm uses the normal pipeline. The after arm disables the named pass.
Both use the same workload and native controls. See the
[Core optimizer guide](../core/tools/optimizer.md) for pass names and IR replay.

The default run measures 36 native cases across 27 workloads. Each case checks its result and times the same operation in Vive, Clang++ and Rust. Supply two Vive checkouts to measure the effect of a compiler change on the same inputs. The maintained cases and optional studies are listed in [suite.toml](suite.toml).

```sh
./benchmarks/bench list
./benchmarks/bench list --area stdlib
./benchmarks/bench run --out /tmp/vive-bench
./benchmarks/bench run png-paeth --built /tmp/vive-bench --out /tmp/vive-png
```

The [32-case unification comparison](results/2026-11-02-curated/README.md) took 3.07–3.11 s on an M5 Max and 2.62–2.64 s on a Xeon Platinum 8573C with prepared products. Four cases added for loop optimization cover checked partial writes, hash collision chains and two-dimensional scheduling.

The [standard-library qualification](results/2026-11-07-stdlib-composition/README.md) compares empty, singleton and growing hash collections and shared vector deduplication on M5 and Xeon.

The [checked SSA study](results/2026-11-03-checked-ssa/README.md) measures procedure construction and complete C export. It includes a stage profile for PNG and a comparison of every observed bounds decision. The [Core compile-time comparison](results/2026-11-03-core-compile-time/README.md) measures faster SSA construction on linked modules and wide frames, with byte-for-byte C and Rust output comparisons.

The [typed loop and container comparison](results/2026-11-03-typed-loop-bodies/README.md) separates runtime, Core optimization, C export and Clang compilation across 44 native cases on M5 Max and Xeon 8573C.

The [optimization policy comparison](results/2026-11-03-optimization-policy/README.md) measures fresh allocations, plan selection, scans, interleaved recurrences and collection policies on the same 44 shapes. It includes legal implementation alternatives and their measured costs.

The [DocID, B-tree and transpose comparison](results/2026-11-03-runtime-regressions/README.md) includes both release baselines, held-out key and tree histories, and the measurements used to price affine transpose tiles.

The [word-layout comparison](results/2026-11-03-word-layout-costs/README.md) measures short byte comparisons and eight-byte transposes across fresh lengths, pitches, alignments and partial tiles.

The [LLVM lowering comparison](results/2026-11-03-llvm-lowering/README.md) measures portable transpose shuffles, signed-product narrowing, and downstream inlining on both CPUs.

The first run builds the checked-out Core compiler and native products as needed. The last command reuses the build on the same host. The runner needs Python 3.11 or later, Lake, Clang, clang++ and rustc. It can use the matching Lean toolchain in `.research-cache/toolchains/` or one selected with `--lake`. Use a full checkout so the original workload sources and fixtures are available.

| Area | Native cases | Operations |
|---|---:|---|
| Core | 8 | Bounded byte scan, successful and partially refused byte addition, owned-buffer compaction, complete and truncated record reads, recursive call frames on either side of a frame boundary |
| Standard library | 15 | Early and late DocID mismatches, UTF-8 ownership, overlapping slice moves, vector and hash-set reservation, hash-map insertion and consuming iteration, policy-table collision chains, B-tree split and retention, wrapped deque growth, owning heap operations |
| Surface | 1 | AV1 header decoding through a Surface borrowed-byte wrapper |
| FFmpeg | 7 | WavPack bit reads, PCM copy, padded RGBA transpose, PNG Paeth rows, escaped H.264 NAL scanning, recorded Matroska packet queues, planar-to-packed pixel conversion |
| DefraDB | 5 | Canonical field encoding, stored UUIDv5 document IDs, parent block hashing, index-order decisions, overlapping Regolith LZ4 matches |

Cases with two inputs expose a meaningful boundary. The DocID comparison distinguishes a mismatch near the beginning of the original key from one after 39 common bytes. The two record inputs distinguish a successful second read from a truncated record that must still return its first field. The PNG case cycles through 76 recorded Paeth rows and checks every reconstructed byte.

## Compare pre- and post-unification Vive

The historical comparison uses `b5df8260c` before unification and `c6014b6e7` after it. Build both editions from the same suite checkout. Both receive the same benchmark source and corpus, and each uses its own runtime.

```sh
git worktree add --detach ../worktrees/vive-perf-before b5df8260c36f9208b1617c1a51c9fc84aace0bed
git worktree add --detach ../worktrees/vive-perf-after c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd
./benchmarks/bench run --before ../worktrees/vive-perf-before \
  --after ../worktrees/vive-perf-after --seed 20261102 --out /tmp/vive-run-a
./benchmarks/bench run --built /tmp/vive-run-a --seed 7112026 --out /tmp/vive-run-b
./benchmarks/bench compare /tmp/vive-run-a/results.json /tmp/vive-run-b/results.json \
  --baseline before --minimum-effect 0.05
```

Use `--baseline cpp` or `--baseline rust` for the language comparisons. A ratio above one means the post-unification Vive arm took longer. The default uses eight balanced blocks and targets one millisecond for the fastest arm. For a longer measurement, pass `--blocks 16 --sample-ms 3`. On Linux, `--cpu` pins the timed driver to an allowed logical CPU. Read repeated results from each host separately.

## Inspect a result

```sh
./benchmarks/bench check png-paeth --built /tmp/vive-run-a --out /tmp/vive-check
./benchmarks/bench report /tmp/vive-run-a/results.json --rank before --limit 8
./benchmarks/bench diagnose png-paeth --out /tmp/vive-run-a
./benchmarks/bench replay png-paeth --built /tmp/vive-run-a --arm after --calls 1 --seed 20261102
```

`check` saves the independent correctness witnesses and per-case failures. `diagnose` writes the per-arm assembly, generated-C diff and build-command locations. For an exact sample replay, take the case, arm, seed and call count from its saved observation. Use `prepare --out DIR` followed by `run --prepared DIR` to separate source emission from native compilation and execution.

## Scoped studies

Eight studies cover operations outside an isolated native call. They measure Core range planning, a Surface provider edit, typed slice copies, owning-set allocation, the FLAC planner in AVCodec, a 1080p Sobel filter graph, a DefraDB query node and persistent index creation. A ninth entry checks HTTP replication across four writer and replica configurations. Its elapsed time covers the whole functional check.

```sh
./benchmarks/bench study
./benchmarks/bench study --area defradb
./benchmarks/bench study core-indexed-range-planning
./benchmarks/bench study ffmpeg-sobel-fma-graph-clock -- --help
```

The Sobel shipping comparison runs on Linux x86-64 with AVX-512. The two whole-server DefraDB entries share a persistent cache of stock and substituted CLIs built from pinned source. Prepare the pair once, then reuse it for both operations.

```sh
./benchmarks/bench study defradb-rust76-http-replication -- --prepare-only --cache /tmp/vive-db-apps
./benchmarks/bench study defradb-index-materialization -- --cache /tmp/vive-db-apps
./benchmarks/bench study defradb-rust76-http-replication -- --cache /tmp/vive-db-apps
```

Pass `--original /path/to/defra` to measure the index operation with a single existing Rust76 CLI. These entries have separate preparation requirements. The compiler and application studies can build pinned SDKs, native libraries or complete servers on their first invocation. See the [range planner](studies/core/range_planning/README.md), [scalar slice copies](studies/stdlib/scalar_slice_copy/README.md), [Sobel graph](studies/ffmpeg/sobel_graphs/README.md), [DefraDB query node](studies/defradb/query_node_linker/README.md) and [replication check](studies/defradb/rust76_replication/README.md) for source preparation and optional observers. Use `study ID -- --help` for that entry's cache and artifact options.

## Maintain the suite

`catalog.py` reads native case definitions, `suite.toml` selects the maintained workloads, `build.py` prepares and compiles their products, and `measure.py` pairs observations and calculates intervals. `native/` contains the shared ABI driver and clock. Keep inputs, native workload code and independent controls together under `cases/`. Put a compiler, allocation or application observer under `studies/` when its timed operation needs a different process boundary.

Use the [microbenchmark policy](POLICY.md) to decide when to reuse, add or retire a case. Run `make test-bench-unit PYTHON=python3` for fast selection, accounting and statistics tests. `make test-bench-integration` exercises real compilers, Git worktrees and child processes. `make test-bench` runs both scopes. Use `./benchmarks/bench check CASE` for a workload's native ABI checks.

Use the [historical index](HISTORY.md) to recover earlier experiments and the original broad comparison.

A case manifest may declare a `[native]` table of Core module substitutions
(`modules`), instruction grants (`assembly`) and C++/Rust comparison sources (`control_sources`). The catalog generates
a `-native` variant of each shape. It uses the same inputs, result checks and
units as the portable case. Vive compiles its instruction implementations directly. The comparison arms
can use independently compiled hardware implementations. Reports record both Clang versions and rustc's LLVM
version so runs can match backend generations explicitly. See the
[CRC32 case](cases/stdlib/bytes/std_crc32/case.toml).
