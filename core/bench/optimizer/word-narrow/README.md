# Narrow logical shifts on Core words

A Core word is 64 bits. When a local word always fits in 32 bits, the C emitter can use a 32-bit logical right shift. Core reduces the shift count modulo 64. If the reduced literal count is 32 or larger, the result is zero. A runtime count or an unproved input keeps the ordinary 64-bit operation.

The compiler tracks literals, copies, masks, XOR, OR, selects, ordering results, bounded table entries, fields of up to four bytes and the raw bits of a binary32 value. A right shift of any word by at least 32 reduced bits produces a narrow result. The planner checks one mask for the worker. Each write may rely on its own destination’s bound and the marked private locals. A marked local starts vacant, so the bound holds from its first write. For each formal the planner asks whether an incoming bound survives both exits. A write that could widen a slot removes its mark and prompts the planner to revisit earlier writes that depended on it. The planner checks the surviving marks against the whole procedure.

A maximum or minimum inside a borrowed row can use a 32-bit local when every update fits. The C emitter widens the local for full-word uses after the loop. When such a local exists, one pass collects the operands of every explicit loan and call. [The storage proof](../../../../proofs/lean/ViveProofs/Renderer/Words/Demand.lean) keeps those slots at full width, including the source and bounds of a window and each actual argument on either exit. Operations with implicit frame effects stop this optimization.

Scalar floating-point operations reserve the storage of their named inputs and destination, allowing an independent bounded accumulator to use a 32-bit local. In [`tag_pair`](words.vive), the first result fits in 32 bits and the second can carry an arbitrary word. The caller can use the first bound independently. Clearing a temporary leaves this property intact. A slot passed more than once needs the guarantee at every position. A helper can use the same guarantees from workers that follow it in the emitted graph. Back edges, foreign calls and call windows supply no bound. Workers share each helper’s summary and a [single check of incoming arities](../../../Vive/Core/Optimize/IncomingArity.lean).

Lean proves the emitted expression agrees with the value read on every reachable reference-machine prefix, including loops, failed byte reads, refused call windows and both helper returns. The proof assumes a checked program, correctly shaped arguments and checked incoming arities. Native C rendering and the C toolchain are separate from this theorem. [Selection](../../../Vive/Core/WordNarrow/Plan.lean) · [Value bound and shift proof](../../../Vive/Core/WordNarrow.lean) · [Reference frame entry](../../../Vive/Core/ReferenceHistory.lean)

## Native results

Each row below gives the range of median nanoseconds per call across entry placements 0, 16 and 32 modulo 64. The PNG experiment used the unchanged checked PNG header and the existing Rust/C++ controls. The unary experiment used the standard bounded bit reader and handwritten Rust/C++ controls that bound the search once and scan eight bytes at a time.

| Workload | C compiler | Parent Vive | Narrow shifts | Rust | C++ |
| --- | --- | ---: | ---: | ---: | ---: |
| Full PNG header | Clang 18 | 16.77–16.86 | 16.70–16.80 | 18.52–18.66 | 21.19–21.43 |
| Full PNG header | GCC 13 | 27.64–27.95 | 27.28–27.58 | 20.38–20.55 | 22.48–22.82 |
| Long unary prefix | Clang 18 | 20.25–20.59 | 20.39–20.55 | 6.57–6.69 | 4.93–5.97 |
| Long unary prefix | GCC 13 | 20.65–21.14 | 21.05–21.13 | 6.67–6.84 | 6.11–6.34 |

GCC's PNG text shrank from 806 to 743 bytes. Clang stayed at 732 bytes. Four of the 24 PNG candidate/parent paired interquartile ranges fell below one, all with GCC on malformed or mixed inputs. The other 20 included one, including every full-header cell. All 24 unary intervals included one in each of two separate control studies. The byte-at-a-time Rust and C++ controls and the eight-byte controls use the same public ABI and checked outcomes. The long-prefix result above is the cost difference between those algorithms. [All native cells](cells.tsv) · [Code and entry sizes](layout.tsv)

The runs used one logical CPU on a shared Xeon Platinum 8573C, one unused sibling per reservation, Clang 18, GCC 13 and Rust 1.95, with an x86-64-v3 target. Each of the three cohorts retained 4,608 timed children and 96 warmups. Every cell contains each of the 24 four-arm orders twice, with 1,048,576 calls per timed child and a checked digest. PNG and the first unary study used logical 68. The eight-byte control study used logical 66 with the same twelve Vive executables as the first unary study. An external setup overlapped part of the first unary reservation. All samples remain included. These are exported-function measurements. Whole-decoder throughput was unmeasured.

## Compiler cost and correctness

The first solver rescanned the procedure after each invalidation. On a 128-word chain with a wide first input, its median pass time was 7.77 ms. The worklist took 52.3 µs. On the small PNG procedure, the worklist took 4.50 µs versus 3.29 µs. Across twelve whole-compiler inputs, the geometric mean of the paired candidate/parent medians was 0.979 for emission, 1.006 for Clang C compilation and 1.003 for GCC C compilation. This compiler-cost run used the integer pass on base `674f459`. [Pass timings](pass-cells.tsv) · [Whole-compiler timings](compile-cells.tsv)

After integration with Core floating-point support at `afed355`, 2,505 compiler requests produced 772 successes and 1,733 refusals. All exit statuses and error streams matched the parent. Of the successes, 91 changed C output, with 154 narrower shifts. The other 681 emitted identical C. All 43,200 directed outcomes and input views matched the Core machine, Clang and GCC. They include high bits on both sides of the width boundary, refused helpers, both field orders, dynamic counts, and binary32 and binary64 raw transports. These floating-point cases exercise raw transport. At the pinned floating-point parent, a separate Clang arithmetic entry can trap on a preexisting unmasked x87 exception. The later canonical x87 correction isolates that arithmetic entry. A fresh build of the corrected composition passed the 5,548-declaration audit and the typed IEEE suite (112 point transfers, four aggregate calls, eight rejections). The timing rows below use the original binaries. [Corrected arithmetic boundary](https://github.com/vive-code-lang/vive/blob/074e5093265f7db6ff231bdbe16867b93e8ee525/core/runtime/ieee.h)

The stock FFmpeg 8.1.1 PNG comparison passed 143 generated images, 64 malformed cases, four file refusals, one unsupported format and 39 FATE images with the instrumented decoder.

From the Core directory, run `lake build`, then `python3 bench/optimizer/word-narrow/check.py --cc clang-18` or substitute `gcc-13`. The check builds `wordNarrowReference` on demand and reuses it on later runs.

To reproduce the unary benchmark, run `python3 bench/optimizer/word-narrow/unary/measure.py` with the existing timing driver's parent/candidate Core paths, revision labels, output directory, compiler commands and CPU. Pass the standard-library directory as `--ports`, use `--calls 1048576 --cycles 2`, and choose `--controls scalar` or `--controls wordwise`. [Workloads](words.vive) · [Numerical oracle](check.py) · [Core replay](Reference.lean) · [Unary timing driver](unary/measure.py)

## Products of signed byte and halfword values

The signed-product fixtures cover signed byte and halfword shifts, copies, joins, full-width bypasses and callee replacements. C emits the same unsigned word multiplication for each. The downstream compiler sees the extensions in SSA and can select a narrower multiply when it preserves the full result. [Word arithmetic](../../../Vive/Core/SignedProductArithmetic.lean)

## Low-word accumulators

In [`peak_quotient`](accumulators.vive), the loop finds the largest
complete four-byte cell. A division elsewhere in the procedure can
return a full word or refuse. [Word demand](../../../Vive/Core/WordDemand.lean)
uses the range at each read to keep the maximum in a 32-bit local.
The [step proof](../../../Vive/Core/WordDemandBounds.lean) preserves
both division operands, the quotient and remainder writes and the
refusal path. The C compiler can vectorize the narrow reduction.

A loop can keep its minimum, maximum or bitwise accumulator in 32-bit
storage across a call when every value fits and the accumulator is never passed.
[The frame proof](../../../../proofs/lean/ViveProofs/Renderer/Words/Demand.lean)
covers both call exits. The [square of a maximum](../../../tests/integration/typed_lanes/maps.vive)
uses the complete value in a 64-bit multiplication after the loop.

[The row benchmark](../../../../benchmarks/cases/core/optimizer/cell_peak/case.toml)
measures one call over 1,024 seeded cells. It varies the starting address,
assembles the reference maximum byte by byte, checks that a partial cell is
ignored and tests refusal on a zero divisor. The timed calls include the
division and return. A slowdown of 10% or more warrants checking whether
the C compiler still vectorizes the reduction. From the repository root,
run `./benchmarks/bench check opt-u32-peak` to compare Vive, C++ and Rust.

On x86-64 Linux, use the same generated C to measure GCC alongside the
standard Clang and Rust builds.

```sh
d=$(mktemp -d)
./benchmarks/bench check opt-u32-peak --out "$d/build"
p="$d/build/prepared"
gcc -std=c11 -O3 -march=native -shared -fPIC -I "$p/runtime/after" \
  "$p/kernels/cell_peak/after.c" -o "$d/peak.so"
./benchmarks/bench run opt-u32-peak --built "$d/build" --variant gcc "$d/peak.so" --out "$d/result"
```

A private word can use 32-bit storage when each use needs only the low bits or the upper bits are known to be zero at that instruction. The analysis follows dependencies across modular sums, differences, products and bitwise operations. A full-width observation without a suitable bound keeps the relevant operands wide. Formal arguments keep their original representation.

The reference proof covers reachable primitive steps, including refused byte reads. The control-flow edge, memory and projected output agree. When the mask needs no range facts, the proof also covers unreachable instructions. The two input frames can differ arbitrarily in the upper 32 bits of selected locals. The executable examples include a two-byte loop with early refusal, overflowing sums and products, and a control-flow exit that observes the otherwise discarded high word. [Selection](../../../Vive/Core/WordDemand.lean) · [Reference proof](../../../Vive/Core/WordDemandBounds.lean) · [Examples](accumulators.vive)

