# Compiling structured Surface bodies in Lean

Checking the original 108 production procedures now costs 1.9 ms more than handwritten Core on M5 Max and 4.5 ms more on Xeon Platinum 8573C. The old gaps on those machines were 62.0 and 121.2 ms. The study held the authored procedures fixed at `a7b4ca09c` while changing the compiler. The current native measurements used the combined project revision `f1fbf06bf`. [Implementation](https://github.com/vive-code-lang/vive/tree/f1fbf06bffc354795010c95ec83bb134c0f40e7b) · [Previous lift](../2026-11-16-surface-lift/README.md)

## Where the compiler spent the time

The old Lean loader launched CPython, passed every framed source unit through JSON, and parsed the expanded Core text on its return. The 726-line Surface fixture became 2,696 lines. Both implementations still pay for Core admission. The new file frontend lexes each structured body in Lean, resolves its word and view operations, and hands Core located instruction lines in memory. A self-contained Surface `module` or a logical package definition still uses the Python Surface checker. [File loader](../../../core/Vive/Source/Module.lean) · [Body lowering](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Body.lean) · [Package frontend](../../../surface/compiler/package_bodies.py)

| Median, ms | M5 Max | Xeon |
|---|---:|---:|
| Start the old Python interpreter | 13.5 | 7.5 |
| Start it and import the old frontend | 34.3 | 54.8 |
| Start, lower all bodies and serialize them | 56.0 | 114.0 |
| Check the emitted Core text in a separate invocation | 27.9 | 46.2 |
| Old complete check, handwritten Core / Surface | 24.6 / 86.6 | 45.1 / 166.4 |
| New complete check, handwritten Core / Surface | 25.6 / 27.6 | 45.5 / 49.9 |
| New in-process parsing and lowering only, Core / Surface | 0.39 / 1.54 | 1.03 / 3.88 |

The first three clocks are cumulative. The old stage profile used 16 samples after a warmup per command. The new complete check used 41 interleaved pairs with randomized ordering. The last row used 61 samples with the same files already in memory and consumed the resulting instruction lines.

| Build stage, median ms | M5 Core | M5 Surface | Xeon Core | Xeon Surface |
|---|---:|---:|---:|---:|
| Load, check and export 84 C workers | 43.1 | 46.5 | 62.4 | 68.4 |
| Compile those workers with Clang | 396.4 | 397.3 | 109.4 | 109.2 |
| Cold package build | 347.5 | 344.3 | 312.4 | 334.1 |
| No-op package build | 172.0 | 167.4 | 67.6 | 67.3 |
| Rebuild after editing one helper | 325.7 | 337.5 | 306.3 | 333.2 |

These are nine runs per stage. Both source languages rechecked one procedure and rebuilt one object on an edit. A no-op rebuilt zero objects. The package also includes a small exported helper. Clang runs downstream of both frontends.

From 16 to 1,024 procedures, the isolated Surface frontend's fitted exponents on the largest four sizes were 1.00 and 0.98 in one file on M5 and Xeon. With four procedures per imported file they were 1.03 and 1.06. Varying operations within one procedure gave 0.96 and 0.92. At 1,024 procedures in 256 files, a complete Surface check took 69.2 ms on M5 and 124.4 ms on Xeon. Handwritten Core took 53.9 and 91.2 ms. These fits describe the measured profiles and sizes.

## Why the source moves regressed

| Previously withheld procedure | What changed after translation | What recovered the real caller |
|---|---|---|
| `ascii_radix_digit` | The translation returned the decimal result first. The inlined signed parser got a different branch layout. | Keep the letter work on its own arm and return the decimal result at the end. Canonical fallthrough and shared return tails keep early exits cheap. |
| `span_digits` | Splitting the bounds test, byte read, digit predicate and final success test changed the JSON scanner's loop exits. | Put the extent and digit test in one short-circuit loop condition. The byte is read only after its extent check succeeds. |
| `i64_checked_add` | A mathematically equivalent XOR/AND overflow test generated a different instruction chain inside saturation and timestamp rescaling. | Compute the common sign and test the result sign only when the operand signs match. |
| `ima_required` | Checked subtraction repeated the ordering comparison on a path that already established it. | Carry unsigned order across the short-circuit edge. `cap - first` keeps its checked source semantics and lowers to one subtraction on that edge. |
| `rice_fold` | A checked shift of one by a masked count added guards. Narrowing the arithmetic count to 32 bits also hid its relationship to the original word from LLVM. | Prove the count and shifted value fit, use Core's modulo-64 shift operand, and keep dynamic word-shift counts in their native carrier. The entire FFV1 line decoder matches. |

All five procedures and their previously affected public callers produced the original native instruction bytes on both hosts. Generic edge facts also recovered Ogg serial-number addition, QOI extent multiplication and WebP packet length checks. Shared handling of a failure edge and literal return avoids generating several copies of a common exit. [Bounds](../../../core/Vive/Surface/Bounds.lean) · [Branch layout](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/core/Vive/Surface/Control.lean) · [Core word representation](../../../core/Vive/Core/WordDemand.lean)

Y4M seek illustrates how to write safe arithmetic cheaply. After `count <= (cap - base) / stride` succeeds, `base + count * stride` fits even with the ordinary checked operators. The compiler records the divisor and available capacity, keeps the relation through immutable bindings, and discards a mutable count's proof across a write or loop. An alternative that directly checked the multiply and add without the quotient ran faster on Xeon but 19% slower on the M5 small-input tape. The quotient version matched handwritten Core on both. Five held-out functions exercised flipped inequalities, copies, a replaced count and an unrelated addend against 177,805 expected outcomes computed with unbounded integers. [Authored seek](https://github.com/vive-code-lang/vive/blob/a7b4ca09c06273d3737f395df4454a6d0c299414/ports/ffmpeg/y4m.vive) · [Regression coverage](../../../core/tests/integration/packages/mixed_check.py)

The wider screen replayed all 75 previously withheld scalar and byte translations without editing their original alternatives. Nineteen produced the same standalone instructions on both CPUs with the new compiler. Rewriting the signed-addition and JSON cases and retesting the full callers brought the production total from 113 to 134. They now cover 105 files. The 21 additions comprise three stdlib, one DefraDB and 17 FFmpeg procedures.

`sws_row_bytes` remains in Core. Keeping its format decisions in source order produced an identical standalone helper on both hosts. Once inlined, the M5 conversion changed register allocation and Xeon produced a different resize worker. With valid images the 95% upper bounds on the boundary-tape time ratios were 1.017 and 1.016. That did not meet the existing performance gate. Of the 188 original candidates, 54 remain in Core. The evidence includes their individual results. [Native admission policy](../../studies/core/surface_lift/README.md)

## Native execution

Each host compared 219,309 input cases across the 134 accepted procedures. The comparisons cover success and refusal, caller-visible retained words, and borrowed buffers. All agreed with the historical Core bodies at `2d03dfdce`. Of the 134, 133 produced identical complete object files to their Core counterparts on each host. The remaining helper, `mkv_end_tick`, was faster on both timed distributions. The full caller scan compared 85 public exits from 97 proposed roots. Twelve require an external native provider. Of the 85 compiled roots, 84 had identical machine code, loadable sections and relocations. The remaining AV1 sequence-header parser was faster.

| Changed native code, ns per call | M5 Core | M5 Surface | Xeon Core | Xeon Surface |
|---|---:|---:|---:|---:|
| Matroska end tick, small | 1.24 | 0.94 | 3.07 | 2.86 |
| Matroska end tick, boundary | 1.44 | 1.20 | 2.66 | 2.43 |
| AV1 sequence header, representative | 55.09 | 30.70 | 51.62 | 43.73 |
| AV1 sequence header, boundary | 56.30 | 29.96 | 50.91 | 43.04 |

M5 used Apple Clang 21 and Xeon used Ubuntu Clang 18.1.3, with the same toolchain and flags for both source languages on each host. The helper confirmation used 99 interleaved pairs of two million calls on each tape. The AV1 comparison used 61 pairs of 200,000 calls. A prior Xeon timing flagged `resize_index` even though only its register choice differed. Expressing the rounding bias before the product restored exact instructions for that helper, including its callers.

The native FFV1 row oracle exercised 380 successful round trips, 30,932 pixels and 8,532 signalled residuals. It retained the two expected 19-bit differences from pinned stock FFmpeg. The standard library and mixed package integration checks exited 0. The merged Surface suite exited 0 with 2,877 tests and 38 skips. The paired-spec check exited 0 across 20 contracts, 42 retained features and 24 resource profiles.

## Source size and replay

Across 134 implementations, body tokens fell from 7,914 to 5,194 and complete procedure tokens from 10,724 to 8,458 using `o200k_base`. For the 21 additions alone the corresponding counts were 1,681 to 1,176 and 2,139 to 1,701. Complete procedures include their physical frames and still fall short of the 2× source target.

The [study guide](../../studies/core/surface_lift/README.md) gives the commands for native comparison, package timing and scaling. Pass `--authored a7b4ca09c` to `compile.py` to reproduce the fixed compiler cohort. Restore the raw data and reproduction scripts with `python3 scripts/artifacts.py restore native-framed-surface-20261116 --from release`. The earlier Python stage profile requires the historical compiler and source adapter. [Release evidence](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/native-framed-surface-20261116.tar.gz)
