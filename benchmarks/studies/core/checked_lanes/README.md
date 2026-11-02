# Checked arithmetic on native rows and maps

These studies measure guest instructions inside the original native operation. The five Sobel studies call the real FFmpeg port on four complete rows by default. They read the original gray frame and compare every interior output byte with stock FFmpeg. The IEEE study checks complete binary32 square-root maps, and the byte study checks both a guarded sum and the actual FFmpeg XOR blend. Each normal command builds the selected historical sources once and reuses its prepared compiler, generated C and native products.

| Study | Source treatment | Original marked observations |
| --- | --- | ---: |
| `core-sobel-magnitude-lanes` | Initial checked magnitude, issued packed magnitude and a four-lane emitted-C treatment | 6 |
| `core-sobel-stencil-policies` | First and final checked stencil emitters, explicitly widened 32/64-bit integer gradients and loop fission | 12 |
| `core-sobel-fma-dispatch` | Forced FMA and generic target builds across the first and corrected runtime feature gates | 16 |
| `core-sobel-word-sinks` | Projected gradient guards, packed word sinks and target-specific hosted lane dispatch | 26 |
| `core-sobel-libm-policy` | Checked row sinks under GNU math-errno, with the held, strict-libm and joined compiler sources | 16 |
| `core-ieee-map-lanes` | Seven checked map roots, f32/f64 square roots, captured arithmetic, finite/NaN inputs and independent sqrt32 controls | 104 |
| `core-checked-byte-lanes` | Two-view checked addition and the FFmpeg C/SSE2/AVX2, C++ and Rust XOR controls | 22 |

The word-sink package repeats the two final stencil-emitter observations. The table contains 202 original occurrences and 200 distinct traces. The 32/64-bit Sobel treatments change integer gradient arithmetic. The historical row always requests binary32 fused magnitude and scale. The typed IEEE map study separately runs actual binary32 and binary64 operations.

## Running and diagnosing a case

```sh
./benchmarks/bench study core-sobel-stencil-policies
./benchmarks/bench study core-ieee-map-lanes -- --shipping
./benchmarks/bench study core-checked-byte-lanes -- --list-cases
./benchmarks/bench study core-checked-byte-lanes -- --case 22863/profiles-frozen/clang-sum-new --full --artifacts /tmp/vive-byte
./benchmarks/bench study core-sobel-libm-policy -- --policy-checks
./benchmarks/bench study core-sobel-fma-dispatch -- --policy-checks --full
```

`--all-cases` runs every source/target combination at the small extent. `--full` restores 1,078 complete Sobel rows, 1,080 blend/sum rows or 16 passes over 8,192 IEEE elements. `--shipping` reissues the original workload under the frozen pre- and post-unification compilers and compares applicable independent controls. `--check-only` executes the native witness without instrumentation. `--prepare-only` builds the native actor without running it. `--history` reads the original measured rows and source roles. `--report FILE` writes the fresh observations, and `--artifacts DIR` retains the raw Callgrind data.

The full Sobel caller checks 2,067,604 interior pixels. The C++ and Rust controls implement fused binary32 magnitude and both original clipping rules on the same valid frame. Each host compiler retains its original target and math flags. The independent sqrt controls cover binary32. The guarded addition masks the two input images to six bits so the measured full-image sums succeed. The XOR control calls the original FFmpeg 8.1.1 blend C and x86 assembly symbols. See the [FFmpeg fixture and licensing notes](../../ffmpeg/sobel_frames/NOTICE.md).

The optional FMA check runs the original four emulated CPUs with libgcc and compiler-rt. It records both the usable feature mask and whether the named checked FMA helper executed. The strict libm check observes the checked status, complete destination, `errno`, MXCSR, x87 state and exceptions. Full mode covers all 746 original input histories across their recorded rounding and alias combinations. It performs 25,152 observations per compiler pair.

Use Linux x86-64 with AVX2, FMA, Lean 4.19.0, Clang 18, GCC 13, Rust 1.88 and Valgrind. The XOR controls also use NASM and FFmpeg 8.1.1. An existing source and configured build can be supplied with `--ffmpeg-source` and `--ffmpeg-build`. Otherwise the study fetches and configures the pinned source in its cache. The optional CPU check uses QEMU x86-64 and the Clang 18 compiler-rt runtime. Set `--compiler-rt` if the runtime is installed in a separate Clang resource directory.

[Measured comparisons and emitted instructions](../../../results/2026-11-02-history/evidence/research/core-checked-lanes.md)
