# Checked forward-overlap copy on the M5 Max

At period 17 and count 4,096, the provider-free Surface loop took **984 ns/call**.
The ordinary checked Core byte loop took **45 ns/call**. In 12 paired blocks the
median ratio was 21.55× (range 17.66–22.18×). Both programs copy forward over
the current backing and preflight the whole requested extent. The special
small-period paths in the tuned Core implementation do not explain this gap.

## Runtime

Median ns per complete call, with one output byte consumed. The original
[FFmpeg backpointer clock](https://github.com/vive-code-lang/vive/blob/5703b67a1eda7c85bee126c50ea5b6ea9f6dcd50/ports/ffmpeg/avutil/backptr/clock.c) varied
the history byte on every call. The receiver checked the accumulated output
against an independent periodic formula for every measured sample.

| Period | Bytes copied | FFmpeg stock | Tuned Core | Core byte loop | Surface inline | Surface shared |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 128 | 3.68 | 3.09 | 14.21 | 119.83 | 119.69 |
| 2 | 128 | 2.65 | 3.05 | 14.68 | 86.27 | 86.38 |
| 3 | 128 | 4.55 | 14.57 | 14.40 | 63.73 | 63.20 |
| 4 | 128 | 2.70 | 3.04 | 11.89 | 51.51 | 51.84 |
| 17 | 128 | 7.93 | 9.21 | 11.73 | 36.49 | 36.40 |
| 17 | 4,096 | 42.54 | 47.30 | 45.41 | 983.83 | 985.05 |
| 64 | 4,096 | 39.00 | 41.93 | 40.47 | 100.22 | 100.77 |

The clock used the original seven shapes, 65,536 short calls or 8,192 long
calls per sample, and 12 counterordered blocks (420 samples). The macOS C11
build used CLOCK_MONOTONIC after its SDK hid CLOCK_MONOTONIC_RAW in the
original strict POSIX compilation. Only the recorded symbols and checked-call
selection changed in the observer. The C compiler was Apple Clang 21 O3 and the
build had no LTO. The stock library came from FFmpeg n8.1.1.

## Why the loop plan changes

1. Surface emits a comparison, writes 1 or 0 on its two successor edges, then
   branches on that value at the join. The loop report gives this Source worker
   no trip and one advancing read. A scratch direct edge restores the trip
   analysis. Explicit source/destination/count recurrences expose both byte
   progressions. Neither change alone recovers the fast path.
2. With both changes the optimizer selects an element-counted scalar loop.
   The [bulk-transfer walk](../../../core/Vive/Core/Optimize/Loops/Bulk.lean)
   follows jump and operation-success edges. A remaining comparison inside a
   lap prevents that walk from recognizing the copy. Giving the worker its own
   checked extent preflight also leaves these comparisons in place.
3. With all distance/count/preflight and counter semantics matched, the
   optimizer selects the existing bulk copy only when redundant domain and
   arithmetic comparisons are both removed from the scratch IR. It emits
   `vv_copy_ordered`, which preserves forward-overlap behavior.

| Worker with explicit preflight, direct loop test and three recurrences | Core recipe | 17/128 ns | 17/4,096 ns | 64/4,096 ns |
|---|---|---:|---:|---:|
| All checks present | Element-counted scalar | 37.0 | 1,036.5 | 1,030.5 |
| Omit redundant domain comparisons only | Element-counted scalar | 36.9 | 1,005.6 | 987.5 |
| Omit redundant arithmetic comparisons only | Element-counted scalar | 36.8 | 1,040.3 | 102.5 |
| Omit both under explicit checked preflight | Bulk copy | 13.0 | 47.1 | 40.3 |

Under the preflight, `back+count <= length`; on each executing lap the
countdown is positive and both positions precede the end. The loaded octet is
at most 255. These are the mathematical reasons the omitted comparisons hold
for **this** control. Each diagnostic first passed the original 25,740 valid
calls and 25,157 checked refusals before its eight-block timing. The production
compiler and Source retained every guard. A production solution must derive
the relevant facts and preserve all observable side exits. [Compiler issue #386](https://github.com/vive-code-lang/vive/issues/386)

Six independent negative/positive controls use a genuinely narrow loaded byte or
destination index. A later narrow-byte failure leaves the first successful
write visible. When the destination is limited to 0–2, the third iteration
traps after writing indices one and two. The old caller output sentinel and all
surrounding bytes matched in 12 Reference and 24 native observations. These
cases give the optimizer a counterexample to treating all comparisons as
redundant. [Observable guard packet](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/backpointer-guard-effects-20261113.tar.gz)

## Compile time

Fresh command invocations, warm files/tools, median wall milliseconds across
eight counterordered rounds. The untimed checks compared each Source-to-Core and Core-to-C output byte for
byte with its setup output. Native runtime and linker time are outside these numbers.

| Program | Source to checked Core text | Core native export to C | Clang O3 object |
|---|---:|---:|---:|
| Tuned Core | — | 26.37 | 53.96 |
| Core byte loop | — | 24.90 | 45.33 |
| Surface inline | 194.60 | 25.85 | 42.45 |
| Surface shared | 197.80 | 25.53 | 41.80 |

The runtime and compile clocks used `5703b67a1`, including original Source
`6892e311e`. The six observable-guard cases used `330afaeb1`. No core/Surface
compiler code changed between those two revisions.

The [clock and checked-shape packet](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/surface-backpointer-clocks-20261113.tar.gz)
contains all samples, exact Source and Core variants, loop reports, generated C,
first clock compile failure, compile-stage results and saved reader.

```sh
python3 scripts/artifacts.py restore surface-backpointer-clocks backpointer-guard-effects --from release
base=.research-cache/evidence/pattern-in-scope
python3 -O "$base/surface-backpointer-clocks-20261113/review_saved.py" "$base/surface-backpointer-clocks-20261113"
python3 -O "$base/backpointer-guard-effects-20261113/review_saved.py" "$base/backpointer-guard-effects-20261113"
```

[Direct-condition follow-up](DIRECT-CONDITIONS.md) compares the compiler change
on FFmpeg and DefraDB, including the native fallback’s tail at period 64.

The [ordered-copy follow-up](ORDERED-COPY.md) measures the subsequent Core
transfer on the unchanged Surface program, including two Xeon C compilers,
compile time, native size and a short-copy regression on Xeon/Clang.
