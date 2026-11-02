# Compiler and historical workload diagnostics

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
