# Vive performance benchmarks

Run one procedure or a short recorded call sequence against its Clang C++ and Rust controls. Each case owns its input history, independent expected outputs, refusal checks and unit of work. Browse by component. [Core](cases/core/) · [Standard library](cases/stdlib/) · [Ports](cases/ports/) · [Surface](cases/surface/)

Use `coverage` to find the benchmark behind an earlier performance result. The registry distinguishes native call timing from compiler, allocation, instruction, artifact, authoring and application studies. Each record gives the original source, the observation boundary and its runnable cases or study. The [history inventory](HISTORY.md) describes how the repository and retained development branches were searched.

    ./benchmarks/bench list
    ./benchmarks/bench coverage --area stdlib --details
    ./benchmarks/bench coverage hash-clear
    ./benchmarks/bench list 'hash-clear-*'
    ./benchmarks/bench run --area stdlib --representative --quick
    ./benchmarks/bench study
    ./benchmarks/bench study runtime-set-heap --help
    ./benchmarks/bench run compact-mixed --out .research-cache/microbench/compact
    ./benchmarks/bench diagnose compact-mixed --out .research-cache/microbench/compact

The runner needs Python 3.11+, the repository's Lean/Lake toolchain, Clang, clang++ and rustc. It builds the Core compiler using Lake on `PATH` or the matching toolchain in the repository's `.research-cache/toolchains/`. Set `--lake /path/to/lake` for another installation. `--cc`, `--cxx` and `--rustc` select native compilers. The default artifact directory is timestamped under `.research-cache/microbench/`.

The [historical performance comparison](results/2026-11-02-history/README.md) runs 1,633 inputs from 445 native kernels on M5 Max and Xeon. It includes the full pre/post, Clang C++ and Rust cohorts, generated-code experiments and source-backed studies of the original product, allocation, compiler and authoring costs.

The [Core unification study](results/2026-11-02-unification/README.md) compares 13 historical workloads on Apple M5 Max and Intel Xeon, with raw paired samples, controlled diagnostic variants and reproduction commands.

## Compare two compiler revisions

Use separate compiler checkouts and one checkout of the benchmark suite. For the unification study the before revision is the parent of the first shared-IR change. The after revision is the published compiler after the whole-tree audit.

    git worktree add --detach ../worktrees/vive-before b5df8260c36f9208b1617c1a51c9fc84aace0bed
    git worktree add --detach ../worktrees/vive-after 36e7c6ace874c240f31e1272ac0de68084c01165
    ./benchmarks/bench run --before ../worktrees/vive-before --after ../worktrees/vive-after \
        --out .research-cache/microbench/comparison

Both compilers receive the same benchmark procedure and transitive source from the suite checkout. The older compiler reads its storage directive through a small import wrapper when required. Each generated unit links with the runtime from its own compiler revision. Native compiler flags, inputs, driver and clock are common to the arms.

For another CPU, `prepare` saves generated C, runtime sources, controls, driver sources and the case manifest. Copy that directory to the target and run the same suite revision. Only Python and the native C++/Rust toolchains are needed on that target.

    ./benchmarks/bench prepare --before ../worktrees/vive-before --after ../worktrees/vive-after --out /tmp/vive-inputs
    ./benchmarks/bench run --prepared /tmp/vive-inputs --out /tmp/vive-run --cpu 4
    ./benchmarks/bench run png-paeth --built /tmp/vive-run --out /tmp/vive-repeat --seed 71 --blocks 24
    ./benchmarks/bench report /tmp/vive-repeat/results.json
    ./benchmarks/bench report /tmp/vive-repeat/results.json 'png-*' --rank before --limit 5
    ./benchmarks/bench compare /tmp/vive-run/results.json /tmp/vive-repeat/results.json \
        --baseline before --case 'png-*' --status slower --minimum-effect 0.05
    ./benchmarks/bench replay png-up --built /tmp/vive-run --arm rust --calls 8 --seed 71

`--cpu` pins native samples on Linux. On macOS the scheduler selects the CPU. Use a quiet machine for measurements. `check` executes the complete correctness preflight and compares the checksum of one actual call across arms. It saves the witnesses and failures in `verification.json`. Use `--quick` for eight paired blocks with a one-millisecond target, and `--representative` for the first input shape of each selected kernel. Omitting the latter runs every selected shape. Quoted case patterns and repeated `--area` arguments work across list, prepare, check and run.

## What the timer measures

The same C++ host resolves each implementation's native ABI. Corpus generation, library loading, warmup and independent checks run outside the clock. The timed loop consumes observable results. The compaction ABI includes its private allocation, copy and release. The DefraDB policy cases start with the borrowed frames already prepared. Each case README names the larger execution stages excluded from its timing.

Calibration grows the common batch until the fastest arm reaches the target, the slowest arm reaches its wall-time budget, or the case reaches its repetition cap. This keeps prepared-table and mutable-owner measurements practical when fixture construction dominates the marked operation. Each arm runs in its own resident driver for the case. Only one arm executes at a time. Use `--isolated` to start a fresh driver for each observation.

Each block uses the same input seed and batch size for every implementation. Shuffled cyclic orders balance each arm's position across complete cycles. The report gives median nanoseconds per declared unit and the median of the **within-block** after/before, after/C++ and after/Rust time ratios. A ratio above one means the after arm took longer. The interval is a conservative two-sided 95% order-statistic interval for the median paired ratio. Fewer than six blocks yield no finite interval. Completed cases are checkpointed in `samples/`. Raw samples, order, seed, checksums, calibration, call counts, toolchains, CPU and Git revisions are in `results.json`. The `report` command also reads gzipped result files.

`diagnose` saves disassembly for each arm and unified diffs of the generated C and assembly. The build directory retains the C, objects, compiler commands and native driver. Replay a failing input using the driver command printed by the runner. Pass zero calls to exercise only the correctness checks. Comparing the disassembly and repeating a cohort with a new seed helps separate compiler changes, baseline differences and timing noise.

To test a specific explanation, compile a diagnostic shared library that exports the same Vive entry point. Add it to a paired run on the existing inputs. Each variant goes through the same full-output and refusal checks as the stock arms.

    ./benchmarks/bench run png-up --built /tmp/vive-run --out /tmp/vive-fusion \
        --variant fused /tmp/fused.so --blocks 24

The result records the runner revision as well as the source revision used to prepare the portable inputs. A dirty source checkout is marked in the manifest because cases can import Core or port files from outside their own directories.

`compare` reports cases present in every supplied cohort. A direction is reported when each cohort's paired interval excludes one in that direction and its median clears the requested effect. Opposite directions with qualifying intervals are marked mixed. The remaining cases are unresolved. `replay` uses the stored library, symbol, shape and fixture directory, so a recorded seed and call count reproduce the native invocation.

## Module boundaries

`catalog.py` loads case definitions, `build.py` prepares sources and builds native libraries, and `measure.py` pairs observations and calculates the report. `coverage.py` connects the historical records in `coverage/` to the native cases and bounded studies. `native/` contains the shared host ABI loader and clock.

Place a new case beside related cases. Its unique leaf directory name is the kernel key used in export symbols. A case directory supplies a `case.toml`, a native workload and the C++ and Rust controls. The manifest can select existing controls and symbols, the C++ dialect, Rust configurations, fixture files and trusted Core providers. A case-local `source_builder` can instantiate an original typed or generated source with `write_source(root, work)` and optionally materialize its recorded assets with `write_fixtures(root, work, prepared)`. Both compiler revisions receive the same instantiated source. Provider C objects link against their respective Vive runtimes. Control support objects link into the C++ and Rust arms.

The workload implements `bench::exercise`, validates complete results and relevant refusals, then times the declared operation. Cases that isolate an inner operation use the original marker boundary and may set `max_calls` per shape. A history record can name native `cases`, a bounded `replay` command, and the original full `command`. The scope explains what is measured live and which observations are read from archived evidence.

    make test-bench-unit
    ./benchmarks/bench check

The unit tests exercise sampling and paired statistics. The native checks exercise the selected Vive procedure, both language controls and their actual ABI.
