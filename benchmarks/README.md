# Vive performance benchmarks

Run one procedure or a short recorded call sequence against its Clang C++ and Rust controls. Each case owns its input history, independent expected outputs, refusal checks and unit of work. Browse by component. [Core](cases/core/) · [Standard library](cases/stdlib/) · [Ports](cases/ports/) · [Surface](cases/surface/)

## Run a native case

The default run compares the checked-out Vive compiler with Clang C++ and Rust. Run `./benchmarks/bench list` for all case IDs. To narrow the run, list a case family, time one shape, or select the first shape of each kernel in a component.

    ./benchmarks/bench list 'compact-*'
    ./benchmarks/bench run compact-mixed --quick --out .research-cache/microbench/compact
    ./benchmarks/bench diagnose compact-mixed --out .research-cache/microbench/compact
    ./benchmarks/bench run --area stdlib --representative --quick

The native runner uses the Python 3.11+ standard library, the repository's Lean/Lake toolchain, Clang, clang++ and rustc. Use a full suite checkout for the entire catalog. Cases import sources from Core, Surface and ports. If a sparse suite checkout omits a tracked input, run `git sparse-checkout disable` in that worktree. The runner builds Core using Lake on `PATH` or the matching toolchain in `.research-cache/toolchains/`. Use `--lake /path/to/lake` to select Lean while keeping the system Clang on `PATH`. `--cc`, `--cxx` and `--rustc` select native compilers. The default artifact directory is timestamped under `.research-cache/microbench/`. On macOS, the runner sets the deployment target to 14.0 for the Lake compiler build. An explicit `MACOSX_DEPLOYMENT_TARGET` takes precedence.

## Compare two compiler revisions

Run both compiler revisions from the same suite checkout. Vive’s GitHub repository is private. If your clone is shallow, use its authorized Git remote to fetch the two revisions below before creating the worktrees.

    git worktree add --detach ../worktrees/vive-before b5df8260c36f9208b1617c1a51c9fc84aace0bed
    git worktree add --detach ../worktrees/vive-after c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd
    ./benchmarks/bench prepare compact-mixed --before ../worktrees/vive-before \
        --after ../worktrees/vive-after --out /tmp/vive-inputs

Both compilers receive the same benchmark procedure and transitive source from the suite checkout. The older compiler reads its storage directive through a small import wrapper when required. Each generated unit links with the runtime from its own compiler revision. Native compiler flags, inputs, driver and clock are common to the arms.

The prepared directory contains generated C, runtime sources, controls, driver sources and the case manifest. To measure another CPU, copy the directory there and use the same suite revision. The target needs Python and the native toolchains. Run the same built libraries with two seeds, compare their paired ratios and inspect the generated code.

    ./benchmarks/bench check --prepared /tmp/vive-inputs --out /tmp/vive-built
    ./benchmarks/bench run --built /tmp/vive-built --out /tmp/vive-run-a --quick --seed 71
    ./benchmarks/bench run --built /tmp/vive-built --out /tmp/vive-run-b --quick --seed 72
    ./benchmarks/bench report /tmp/vive-run-a/results.json --rank before --limit 5
    ./benchmarks/bench compare /tmp/vive-run-a/results.json /tmp/vive-run-b/results.json --baseline before
    ./benchmarks/bench replay compact-mixed --built /tmp/vive-built --arm rust --calls 8 --seed 71
    ./benchmarks/bench diagnose compact-mixed --out /tmp/vive-built

The report shows all four arms. Use `--baseline cpp` or `--baseline rust` with `compare` to inspect either control. Omit `compact-mixed` from `prepare` to freeze the entire catalog.

With both Vive compilers built, the full four-arm workflow for 2,113 inputs took 223.45 s on a Xeon Platinum 8573C and 662.87 s on an M5 Max. Timing the cached products took 47.19 s and 81.81 s respectively. The representative stdlib command selected 277 kernels and took 23.22 s on the Xeon and 46.80 s on the Mac. Use one case for iteration and the two-seed cohorts for performance comparisons. [Full workflow and phase costs](results/2026-11-02-history/workflow/README.md) · [Warm stdlib command](results/2026-11-02-history/evidence/workflow/stdlib-quick.md) · [Historical performance comparison](results/2026-11-02-history/README.md)

`--cpu` pins native samples on Linux. On macOS the scheduler selects the CPU. Use a quiet machine for measurements. `check` executes the complete correctness preflight and compares the checksum of one actual call across arms. It saves the witnesses and failures in `verification.json`. Use `--quick` for eight paired blocks with a one-millisecond target, and `--representative` for the first input shape of each selected kernel. Omitting the latter runs every selected shape. Quoted case patterns and repeated `--area` arguments work across list, prepare, check and run.

## Run a historical study

Use `--area core`, `surface`, `stdlib`, `ffmpeg` or `defradb` to filter native cases and runnable studies by component. `ports` combines FFmpeg and DefraDB. `compiler` combines Core, Surface and the research registry. Repeat `--area` to combine selections. Family names and quoted patterns such as `--area runtime` and `--area 'hash-policy-*'` select the matching registry files.

The registry family supplies the default component. A record can add a `components` array when it measures another component or belongs to a mixed family. The same selection feeds `list`, `check`, `run`, `coverage` and `study`, so a record's linked native controls and replay IDs stay discoverable together. For example, the registered N64 decoder can be found through both FFmpeg and Core.

Use `coverage` to find the benchmark behind an earlier performance result. Its `cases` are native comparison IDs. Its `workloads` are names within a particular study, such as registered FFmpeg jobs and held instruction-count regions. Use `--details` to see the original source, the operation timed or counted, any required tools or SDKs, and the names you can pass to `run` or `study`. This example measures owned-set allocations using the compiled Core checkout from the comparison above. [History inventory](HISTORY.md) · [Ordinary command outcomes and run times](results/2026-11-02-history/study-defaults/README.md)

    ./benchmarks/bench coverage runtime-set-heap --details
    ./benchmarks/bench study --area runtime
    ./benchmarks/bench study runtime-set-heap --help
    ./benchmarks/bench study runtime-set-heap -- --core ../worktrees/vive-after/core --out /tmp/vive-set-heap

Registered application studies run the real program or its public API. Their guides name the pinned upstream sources, preparation steps and workload selectors. [FFmpeg product studies](studies/ffmpeg/README.md) · [DefraDB product studies](studies/defradb/README.md)

Some historical studies collect peak resident memory with Python's `wait4`. On Linux, changing the launcher's resident memory can change the recorded peak of the same small program. Use `--rss-control` in the FFmpeg product and Surface declaration studies for an independent measurement. For any other original command, build the launcher with `cc -O2 benchmarks/native/rss_launcher.c -o /tmp/vive-rss`, then run `/tmp/vive-rss REPORT PROGRAM [ARG ...]`. The launcher preserves the program's output and exit status and writes its observed peak to `REPORT` in KiB on Linux or bytes on macOS. [Measured launcher effect](studies/ffmpeg/diagnostics/process-rss.json.gz)

## What the timer measures

The same C++ host resolves each implementation's native ABI. Corpus generation, library loading, warmup and independent checks run outside the clock. The timed loop consumes observable results. The compaction ABI includes its private allocation, copy and release. The DefraDB policy cases start with the borrowed frames already prepared. Each case README names the larger execution stages excluded from its timing.

Calibration grows the common batch until the fastest arm reaches the target, the slowest arm reaches its wall-time budget, or the case reaches its repetition cap. This keeps prepared-table and mutable-owner measurements practical when fixture construction dominates the marked operation. Each arm runs in its own resident driver for the case. Only one arm executes at a time. Use `--isolated` to start a fresh driver for each observation.

Each block uses the same input seed and batch size for every implementation. Shuffled cyclic orders balance each arm's position across complete cycles. The report gives median nanoseconds per declared unit and the median of the **within-block** after/before, after/C++ and after/Rust time ratios. A ratio above one means the after arm took longer. The interval is a conservative two-sided 95% order-statistic interval for the median paired ratio. Fewer than six blocks yield no finite interval. Completed cases are checkpointed in `samples/`. Raw samples, order, seed, checksums, calibration, call counts, toolchains, CPU and Git revisions are in `results.json`. The `report` command also reads gzipped result files.

`diagnose` uses llvm-objdump or objdump to save each arm's disassembly under `diagnostics/<case>/` in the build directory. A build with `--before` also produces before/after diffs of the generated C and assembly. The build directory retains the C, objects, compiler commands and native driver. Replay a failing input using the driver command printed by the runner. Pass zero calls to exercise only the correctness checks. Comparing the disassembly and repeating a cohort with a new seed helps separate compiler changes, baseline differences and timing noise.

To test a specific explanation, compile a diagnostic shared library that exports the same Vive entry point. Add it to a paired run on the existing inputs. Each variant goes through the same full-output and refusal checks as the stock arms.

    ./benchmarks/bench run compact-mixed --built /tmp/vive-built --out /tmp/vive-candidate \
        --variant candidate /tmp/candidate.so --blocks 24

The result records the runner revision as well as the source revision used to prepare the portable inputs. A dirty source checkout is marked in the manifest because cases can import Core or port files from outside their own directories.

`compare` reports cases present in every supplied cohort. A direction is reported when each cohort's paired interval excludes one in that direction and its median clears the requested effect. Opposite directions with qualifying intervals are marked mixed. The remaining cases are unresolved. `replay` uses the stored library, symbol, shape and fixture directory, so a recorded seed and call count reproduce the native invocation.

## Module boundaries

`catalog.py` loads case definitions, `build.py` prepares sources and builds native libraries, and `measure.py` pairs observations and calculates the report. `coverage.py` connects the historical records in `coverage/` to the native cases and bounded studies. `native/` contains the shared host ABI loader and clock.

Place a new case beside related cases. Its unique leaf directory name is the kernel key used in export symbols. A case directory supplies a `case.toml`, a native workload and the C++ and Rust controls. The manifest can select existing controls and symbols, the C++ dialect, Rust configurations, fixture files and trusted Core providers. A case-local `source_builder` can instantiate an original typed or generated source with `write_source(root, work)` and optionally materialize its recorded assets with `write_fixtures(root, work, prepared)`. Both compiler revisions receive the same instantiated source. Provider C objects link against their respective Vive runtimes. Control support objects link into the C++ and Rust arms.

The workload implements `bench::exercise`, validates complete results and relevant refusals, then times the declared operation. Cases that isolate an inner operation use the original marker boundary and may set `max_calls` per shape. A history record can name native `cases`, a bounded `replay` command, and the original full `command`. The scope explains what is measured live and which observations are read from archived evidence.

    make test-bench-unit PYTHON=python3
    ./benchmarks/bench check compact-mixed

The fast module tests exercise catalog selection, sampling, paired statistics and study observers. The native check builds and calls the selected Vive procedure and both language controls through their actual ABI.
