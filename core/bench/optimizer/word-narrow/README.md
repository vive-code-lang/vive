# Narrow logical shifts on Core words

A Core word is 64 bits. When a local word always fits in 32 bits, the C emitter can use a 32-bit logical right shift. Core reduces the shift count modulo 64. If the reduced literal count is 32 or larger, the result is zero. A runtime count or an unproved input keeps the ordinary 64-bit operation.

The compiler tracks literals, copies, masks, XORs, selects, ordering results, bounded table entries, fields of up to four bytes, the raw bits of a binary32 value, and values returned by a unary helper that preserves a narrow input on both ordinary exits. A right shift of any word by at least 32 reduced bits produces a narrow result. A worklist removes a candidate after a write can widen it, then revisits its users. The compiler verifies the surviving set against the procedure before emitting a shift. Conflicting writes, foreign returns and unknown effects are conservative.

Lean proves the emitted expression agrees with the value read on every reachable reference-machine prefix, including loops, failed byte reads, refused call windows and both helper returns. The proof assumes a checked program, correctly shaped arguments and checked incoming arities. Native C rendering and the C toolchain are separate from this theorem. [Selection and shift proof](../../../Vive/Values/WordNarrow.lean) · [Reference frame entry](../../../Vive/Values/ReferenceHistory.lean)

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

After integration with the Values floating-point compiler at `afed355`, 2,505 compiler requests produced 772 successes and 1,733 refusals. All exit statuses and error streams matched the parent. Of the successes, 91 changed C output, with 154 narrower shifts. The other 681 emitted identical C. All 43,200 directed outcomes and input views matched the Core machine, Clang and GCC. They include high bits on both sides of the width boundary, refused helpers, both field orders, dynamic counts, and binary32 and binary64 raw transports. These floating-point cases exercise raw transport. At the pinned floating-point parent, a separate Clang arithmetic entry can trap on a preexisting unmasked x87 exception. The later canonical x87 correction isolates that arithmetic entry. A fresh build of the corrected composition passed the 5,548-declaration audit and the typed IEEE suite (112 point transfers, four aggregate calls, eight rejections). The timing rows below use the original binaries. [Corrected arithmetic boundary](https://github.com/vive-code-lang/vive/blob/074e5093265f7db6ff231bdbe16867b93e8ee525/core/runtime/ieee.h)

The stock FFmpeg 8.1.1 PNG comparison passed 143 generated images, 64 malformed cases, four file refusals, one unsupported format and 39 FATE images with the instrumented decoder.

From the Core directory, run `lake build`, then `python3 bench/optimizer/word-narrow/check.py --cc clang-18` or substitute `gcc-13`. The check builds `wordNarrowReference` on demand and reuses it on later runs.

To reproduce the unary benchmark, run `python3 bench/optimizer/word-narrow/unary/measure.py` with the existing timing driver's parent/candidate Core paths, revision labels, output directory, compiler commands and CPU. Pass the standard-library directory as `--ports`, use `--calls 1048576 --cycles 2`, and choose `--controls scalar` or `--controls wordwise`. [Workloads](words.vive) · [Numerical oracle](check.py) · [Core replay](Reference.lean) · [Unary timing driver](unary/measure.py)

## Products of signed byte and halfword values

When both operands of an ordinary word multiplication came from signed byte or halfword operations, their product fits in a signed 32-bit integer. On optimized x86-64 Clang speed builds, Core emits that multiply and extends the result back to a full 64-bit word. This preserves the high bits of negative results and lets Clang recognize packed multiply-adds inside a reduction. Other targets and size builds use the ordinary word multiplication.

The analysis follows word copies and literals, intersects the known operands at joins, and discards facts on writes and on either return from a call that can replace the operand. The signed arithmetic proof covers the portable C operand conversion, every shift count, the absence of signed multiplication overflow, and the complete 64-bit product. A separate theorem connects the selected multiply to its actual reference-machine slots and memory. The driver above exercises signed extrema, narrow and wide predecessors, negative literals and both returns from a callee that overwrites a sign-expanded word. [Analysis](../../../Vive/Values/SignedProductPlan.lean) · [Arithmetic](../../../Vive/Values/SignedProductArithmetic.lean) · [Reference-machine proof](../../../Vive/Values/SignedProductBounds.lean)

## Low-word accumulators

A read-only byte loop can keep a word local in 32 bits when every read of that local either updates the same low word or already discards its upper bits. This covers sums, differences, products and bitwise AND, OR and XOR on full words. The compiler widens every operand back to `uint64_t` before performing its ordinary Core operation. Any full-width use, address escape or unsupported instruction disqualifies the local. Formal parameters retain their original representation.

The reference proof checks each admitted machine step, including a refused byte read, with the same memory and control-flow edge. Local representations compose independently. The original and transformed state agree on every formal argument. The executable examples include a two-byte loop with early refusal, overflowing sums and products, and a control-flow exit that observes the otherwise discarded high word. [Selection](../../../Vive/Values/LowWordPlan.lean) · [Reference proof](../../../Vive/Values/LowWordBounds.lean) · [Examples](accumulators.vive)

