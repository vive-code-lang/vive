# Compiler and historical workload diagnostics

For changes to the current loop planner, use the [range-planning study](../range_planning/README.md). The probes below attribute compiler work to individual passes and count instructions in native exports. Some use fixtures from the [original catalog checkout](https://github.com/vive-code-lang/vive/tree/ffe98f2425b0adddb0297842b127ad5673c5f71c/benchmarks). Run those probes there to reproduce their original comparisons.

Run from the repository root. Set `VIVE_BENCH_CORE=/path/to/checkout/core` or pass `--core` to choose the compiler. Build `nativeC`, `kernelC` or `optimizerFrame` in that checkout as needed. Each command accepts `--out DIR` to retain its products and JSON.

```sh
python3 benchmarks/studies/core/optimizer/probe.py scaling
python3 benchmarks/studies/core/optimizer/probe.py --out /tmp/vive-join measured
python3 benchmarks/studies/core/optimizer/probe.py source core/bench/optimizer/holdout/compact.vive compact
python3 benchmarks/studies/core/optimizer/kernel_dsl.py --epilogue
python3 benchmarks/studies/core/optimizer/reserved_map.py --check
```

The compiler probe records fresh wall time, child CPU time and peak resident bytes for each compiler invocation, followed by the generated C byte count and native object text size. `--repeats N` controls the number of compiler samples. `--check` emits and compiles each input once, skipping timing. Add `--before-core /path/to/old/core` to record both compilers on the same input. The older compiler receives its required input prelude outside the timed process. Compilation starts a fresh compiler process. Use the same compiler checkout, C compiler and machine when comparing rows.

| Probe | Input and output |
| --- | --- |
| `source FILE [PROC]` | Compile the complete checked service, or one ordinary exported procedure when PROC is supplied. |
| `scaling`, `reach` | Original generators at two sizes for straight/diverse joins, call fanout, mixed dead chains and late word-bank cascades. |
| `callers`, `forms`, `measured` | Ordinary and bounded shared workers under two/eight callers, commuted/inclusive/same-target guards, and measured owners/spans with or without replacement. |
| `reference` | Complete reference CLI requests for a 32-word weave and both 128-element stable-sort modes, with independent digest checks. |
| `headers` | The original owned transform with equality and inclusive loop-header comparisons. |
| `planning` | The original independent-scan generator with one, eight or 32 workers. |
| `predicate`, `endian` | Generated ASCII-run worker and original 16-bit big-endian/64-bit little-endian readers and writers. |
| `placement` | External DefraDB limit/cursor entries and a caller-local header compiled into the original query host. Both placements run the same 1,512 host-policy checks. |
| `multi` | Four G.711 exports separately and as one batch. Compare each emitted batch translation unit to its individually exported counterpart. |
| `shapes` | Generate 4/64 distinct layout queries from the kernel DSL, Clang C++ and Rust. Load and invoke every entry, count distinct function addresses and report table, text and shared-library bytes. |

On Linux, add `--compiler-ir` before the probe name to run a separate Callgrind pass and count guest instructions in the compiler process. For instructions in generated native code, build the desired case and profile its exported symbol. The zero-call run removes the driver's correctness preflight, and the denominator includes the common driver's warm-up calls.

```sh
./benchmarks/bench check defradb-lww-genesis-fields --out /tmp/vive-genesis
python3 benchmarks/studies/core/optimizer/instructions.py defradb-lww-genesis-fields --built /tmp/vive-genesis --target-cpu x86-64-v3 --out /tmp/vive-genesis-ir
```

Valgrind 3.22 on the Xeon cannot decode every instruction in an AVX-512 host-native driver. `--target-cpu x86-64-v3` replays the build's recorded C, C++ and Rust commands at the same ISA in a separate directory. The timing build remains available. Add `--cache --branches` for simulated read/write/cache-miss and branch events alongside Ir. These counters describe the instrumented ISA.

`kernel_dsl.py` compiles the original Lean `kernelC` affine/AXPY DSL and independent C++/Rust implementations, then checks and measures 23-lane tails and 256-lane rows. `--epilogue` adds the historical LLVM minimum-vector-width intervention as a fourth arm. The output identifies these ratios as `kernelC_over`; they are measurements of that DSL. Ordinary Core pre/post comparisons use `benchmarks/bench`.

`reserved_map.py` runs the original 32-key reserved word-map lifetime. Each call allocates, fills, permutes hits, updates, erases and disposes. It compares the full digest with a separately indexed array and uses the original standard C++/Rust containers and eight-lane Rust implementation. With `--out`, the tool writes a compatible build record for `instructions.py map-reserved-32 --built DIR`. Pass `--before-core /path/to/old/core` to include its checked frame. If the host cannot load a prelinked frame generator, `--lake /path/to/lake` runs that checkout's `FrameEntry.lean` against its built libraries. `--check` verifies complete results for the DSL and map without timing them.

The [registry](../../../coverage/optimizer.json) describes which metrics each historical study actually measured. [Archived studies](history/README.md) retain byte-order, packed-layout and source-flow records that a fresh checkout can inspect.

## Compiler process costs

`optimizer-downstream-c-compilers` separates fresh Vive export time from the subsequent Clang 18 and GCC 13 processes. It compiles the exact DefraDB byte comparator and RIFX PCM swap used in the eight-input byte-order and layout-map cohorts. Public revision `5146bb330` contains the same six source modules as the historical `d05223aa7` application capture. Each generated object must execute ordered, equal and proper-prefix comparisons or a successful and refused 24-bit swap. The two historical tables retain the six additional compiler-cost controls.

```sh
BEFORE=/path/to/before
AFTER=/path/to/after
python3 benchmarks/studies/core/optimizer/probe.py downstream --core "$AFTER/core" \
  --before-core "$BEFORE/core" --repeats 3 --out /tmp/vive-downstream
python3 benchmarks/studies/core/optimizer/probe.py reach \
  --core "$AFTER/core" --before-core "$BEFORE/core" --out /tmp/vive-scratch
```

`profile.json` records elapsed time, wait4 user and system CPU components, their sum, and peak RSS for each timed child. The downstream rows also retain the C compiler version and flags, object and text sizes, and execution witnesses. Use `--check-only` to qualify the emitted objects without timing them. Supply `--downstream-cc` repeatedly to select additional installed C compilers.

## Independent export schedules

`optimizer-export-schedules` compares serial and concurrent entry emission inside one checked source with one, two and four source workers. Setup reconstructs the original fixed `9791ff06` compiler and the two batch frontends, then retains each resulting executable for reuse. The independent single-export compiler supplies expected C bytes. The timer starts before launching source workers and stops after writing all C files.

```sh
export VIVE_BENCH_SCHEDULE_CACHE=/tmp/vive-export-schedule-tools
python3 benchmarks/studies/core/optimizer/export_schedules.py --prepare --lake /path/to/lean-4.19.0/bin/lake
python3 benchmarks/studies/core/optimizer/export_schedules.py --check-only
python3 benchmarks/studies/core/optimizer/export_schedules.py --blocks 3 --out /tmp/vive-export-schedule-run
python3 benchmarks/studies/core/optimizer/export_schedules.py --full --out /tmp/vive-export-schedule-full
```

The default uses four original source groups. The foreign transcode driver retains its declaring-module grant. `--full` selects the original 44 exports and 20 groups. Every block runs all six schedules, and output comparison occurs after each measured interval. The original 24-block position-balanced M5 run and its host-contention notes are in [the historical study](../../../../core/bench/multi-export/README.md).

To isolate GCC loop vectorization in the WAVE compiler cost, run the same downstream study twice with `--downstream-cc gcc-13` and add `--downstream-cflag=-fno-tree-loop-vectorize` to the second command. Compare the independent C compiler clocks and object text in the two output directories. The original WAVE clock exercises all four bit depths on short and wide inputs. For example, this command checks and times wide 24-bit samples in the selected object.

```sh
gcc-13 -O3 -march=x86-64-v3 -Dvive_entry=vive_wav_swap_pcm \
  benchmarks/studies/core/optimizer/history/layout-maps/clock.c \
  /tmp/vive-downstream/after/rifx_swap-gcc-13.o -o /tmp/vive-rifx-clock
/tmp/vive-rifx-clock 6 8192
```

Modes 0–3 use 1–16 samples at 8, 16, 24 and 32 bits. Modes 4–7 use 1,024–1,039 samples at those depths. Modes 8 and 9 cover refused and mixed calls. The retained clock returns elapsed nanoseconds and a digest of the observed outputs. [Original WAVE timing study](history/layout-maps/README.md)

## WAVE word and packed-field maps

`optimizer-wave-layouts` runs the retained WAVE clock, Clang C++ and Rust controls, and each selected Core issuer. On hosts with GNU C it adds GCC's default and loop-vectorization-disabled objects. All public entries are aligned to 64 bytes. Each shape must return the same observed output digest for every arm. The ordinary run uses two blocks of 2,048 calls. The full run uses 8,192 calls and rotates every arm through every position.

```sh
python3 benchmarks/studies/core/optimizer/wave_maps.py --core "$AFTER/core" --before-core "$BEFORE/core" \
  --prepare-only --out /tmp/vive-wave-layouts
python3 benchmarks/studies/core/optimizer/wave_maps.py --built /tmp/vive-wave-layouts \
  --shape wide-16 --shape wide-32 --out /tmp/vive-wave-word
python3 benchmarks/studies/core/optimizer/wave_maps.py --built /tmp/vive-wave-layouts --full \
  --out /tmp/vive-wave-all
```

Select any of `short-8`, `short-16`, `short-24`, `short-32`, `wide-8`, `wide-16`, `wide-24`, `wide-32`, `refused` or `mixed`. Wide calls process 1,024–1,039 samples and short calls process 1–16. From the `core/` directory, inspect the C worker for the 16-bit arm under the same export root.

```sh
lake exe vive loops /tmp/vive-wave-layouts/after/application/ports/ffmpeg/wav_container.vive wav_swap_pcm --proc wav_swap16 --target c
```

The report names each ABI profile, its selected recipe, and the guards and scalar continuations. Use `--json` to retain the original sites, alternative costs, and rejection reasons with a study.
