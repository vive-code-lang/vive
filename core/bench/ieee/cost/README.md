# Floating-point call cost and code size

A 32-tap linear float resampler producing 128 outputs took 31.95 µs in Clang-built Vive and 0.51 µs in FFmpeg's selected x86 FMA3 callback. With stock scalar C forced, the same job took 30.44 µs in Vive and 2.64 µs in FFmpeg. The filter remains far from the systems-code performance target. The separately measured correction to floating-environment admission brought a checked positive integer conversion from 8.19 ns to 2.67 ns under Clang. [FIR measurements](results/clang-fir.csv) · [Header measurements](results/clang-x87.csv)

## Registered resampling callbacks

The harness initializes FFmpeg's real resampler context, runs its DSP selector once, then calls the selected function pointer directly. The Vive arm calls an ordinary C export of the same filter. Both use the same 64-byte-aligned input, coefficient and destination addresses within each process. The source, coefficient banks and output are resident. Before timing, the harness checks the output bytes and each of the three cursor fields. After every timed block it checks the bytes and the accumulated sum of those fields across calls. Times include the call boundary and all work needed to produce the requested output count. [Driver](fir.c) · [Stock source](https://github.com/FFmpeg/FFmpeg/blob/239f2c733de417201d7ad3b3b8b0d9b63285b2b1/libswresample/resample_template.c)

Medians are ns per complete call. The last column gives the median of the 24 same-block Vive/stock ratios and their interquartile range. The FFmpeg library was built with Clang in both rows for each shape.

| Vive C compiler | Float width, taps, outputs | Stock callback | Vive ns | Stock ns | Paired Vive/stock |
| --- | --- | --- | ---: | ---: | ---: |
| Clang 18 | f32, 8, 1 | Scalar, common | 54.51 | 7.80 | 6.945 [6.893, 7.049] |
| GCC 13 | f32, 8, 1 | Scalar, common | 42.83 | 8.11 | 5.255 [5.146, 5.404] |
| Clang 18 | f32, 32, 128 | Scalar, linear | 30,444.66 | 2,638.03 | 11.598 [11.533, 11.634] |
| GCC 13 | f32, 32, 128 | Scalar, linear | 20,784.69 | 2,632.67 | 7.748 [7.703, 7.868] |
| Clang 18 | f32, 32, 128 | Detected FMA3, linear | 31,952.98 | 509.55 | 62.969 [60.763, 65.520] |
| GCC 13 | f32, 32, 128 | Detected FMA3, linear | 16,882.81 | 526.50 | 32.040 [30.945, 33.947] |

The full matrix crosses six format/profile combinations with one or 128 outputs. It retains 1,152 measured arm observations and 96 warmups. Each compiler's address log records the selected function, CPU mask, physical buffers, output width and cursor. The separately qualified 1,688 callback cases include exceptional inputs. Timed samples use finite input and coefficient patterns. [GCC rows](results/gcc-fir.csv) · [Clang addresses](results/clang-fir-addresses.txt) · [GCC addresses](results/gcc-fir-addresses.txt)

## Fixing a format at registration

Six ordinary wrappers fix byte order, element width, interpolation mode and CPU profile. The wrapper still receives each buffer, extent, count and cursor. Both arms call through a function pointer and each case matches stock output and cursor before timing. These are fresh paired runs against a generic export built for this experiment. [Wrappers](supplement/fixed.vive) · [Driver](supplement/fixed.c)

| 128 outputs, 32 taps | Clang fixed/generic | GCC fixed/generic |
| --- | ---: | ---: |
| f32 scalar, linear | 0.991 [0.981, 0.996] | 0.752 [0.730, 0.756] |
| f32 detected FMA3, linear | 1.023 [1.013, 1.041] | 0.990 [0.969, 1.003] |
| f64 scalar, linear | 0.926 [0.881, 0.943] | 0.435 [0.424, 0.495] |

The six standalone Clang objects used 22,736 bytes of text against 7,812 for the generic object. GCC used 41,265 against 11,842. These are summed GNU `size` text columns for the individual objects, before any link-time sharing. This cohort has 1,152 measured arm observations and 96 warmups. [Clang sizes](results/clang-fixed-sizes.txt) · [GCC sizes](results/gcc-fixed-sizes.txt) · [Clang rows](results/clang-fixed.csv) · [GCC rows](results/gcc-fixed.csv)

## Number projection

Three separately compiled entry points take a 64-bit payload and return success plus one output word. Raw float transport copies the bits. Positive and negative integer arms convert to binary64. Corresponding Rust and C++ controls use the same caller-visible output and check rounding controls for arithmetic. C++ calls the baseline Vive control predicate, and Rust implements a matching predicate independently. The direct conversions in the raw data assume the caller already admitted the environment. Each block makes 32 passes over 4,096 deterministic words. All 12,288 expected results are checked before the clock starts. [Harness](number.c) · [Rust control](number.rs) · [C++ control](number.cc)

| Baseline Clang call | Vive ns | Rust ns | C++ ns |
| --- | ---: | ---: | ---: |
| Raw float transport | 1.193 | 1.149 | 1.148 |
| Positive integer | 6.652 | 2.290 | 6.687 |
| Negative integer | 6.633 | 2.575 | 6.643 |

The raw entry symbol is six bytes in each arm. The Vive positive/negative symbols are 73/86 bytes, Rust 78/91 and C++ 73/86. The cohort has 360 measured observations and 30 warmups. [Baseline rows](results/number.csv) · [Symbols](results/number-symbols.txt)

In a second experiment, the same generated Number C was compiled twice in each binary, once with the original header and once with the corrected admission/foreign-restore header. A Rust control uses the same process, input arrays and ordering schedule. The raw CSV labels the corrected arm `split`. The original and corrected sources are pinned in the method record. The correction also prevents a pending x87 exception from trapping at arithmetic admission or on return from a synchronous foreign callback. [Corrected runtime](../../../runtime/ieee.h) · [Pending-exception regression](../pending-x87.c)

| Compiler / conversion | Original ns | Corrected ns | Checked Rust ns | Paired corrected/original |
| --- | ---: | ---: | ---: | ---: |
| Clang, positive | 8.187 | 2.671 | 2.671 | 0.326 [0.326, 0.328] |
| Clang, negative | 8.114 | 3.005 | 3.005 | 0.370 [0.369, 0.372] |
| GCC, positive | 2.913 | 2.590 | 2.588 | 0.889 [0.882, 0.889] |
| GCC, negative | 3.231 | 2.909 | 2.585 | 0.900 [0.900, 0.900] |

The header experiment has 720 measured observations and 60 warmups across both compilers. Code placement and the other linked arms differ between the two Number experiments. Compare arms within their own blocks. The actual Rust `serde_json::Number` factory and database products have separate integration tests. [GCC header rows](results/gcc-x87.csv) · [Experiment driver](supplement/x87.c)

## Reproduce

The baseline compiler and runtime were built from `4a1b8c34071789852897c340f04f71cbcdea6cc3`. The header experiment compiled the baseline-generated units with the exact `f48c20ca7404696cc14e44456789ba74cd2b1ce2` header. The wrapper experiment originally ran with the baseline compiler plus the six-file correction. A subsequent clean build of the full correction commit regenerated the six wrappers and generic filter byte for byte and directly compared the measured corrective header. The bundled LGPL fixture contains the four Vive source files used by the actual registration study and their license. [Emission comparison](results/f48-emission.json) · [Input sources](inputs/fir.tar.gz)

Use x86-64 Linux, the compiler versions in the method record, two already-built Vive checkouts and an out-of-tree build of FFmpeg at the recorded revision/configuration. The `ffmpeg-build/src` directory must point at that source tree. Choose a reserved CPU on the executing machine. The original study used logical 90 on a shared Xeon Platinum 8573C, with its SMT sibling 91 held idle. It used `CLOCK_MONOTONIC_RAW`, alternating FIR arms and balancing all six three-arm Number orders over 24 timed blocks. Blocks -2 and -1 are warmups. These callback and scalar measurements do not time an encoder or database request. [Method](results/method.json) · [Baseline argv](results/base-commands.json) · [Wrapper argv](results/fixed-commands.json) · [Header argv](results/x87-commands.json)

```sh
mkdir -p "$scratch/fir"
tar -xzf inputs/fir.tar.gz -C "$scratch/fir"
taskset -c "$cpu" python3 measure.py --core "$baseline_core" --ffmpeg "$ffmpeg_build" \
  --fir "$scratch/fir/floating.vive" --work "$scratch/base"
taskset -c "$cpu" python3 supplement/replay.py --core "$baseline_core" --corrected-core "$fixed_core" \
  --ffmpeg "$ffmpeg_build" --fir "$scratch/fir/floating.vive" --baseline "$scratch/base" --work "$scratch/extra"
python3 summarize.py
```
