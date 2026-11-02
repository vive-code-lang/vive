# Bounds from remaining bytes

A checked loop often measures a view, computes `remaining = length - cursor`, and reads a word if enough bytes remain. The native compiler can now use that comparison to remove a redundant bounds check. The loop may start at zero or at a caller-supplied position that it has checked against the limit. It may read or write any fixed-width byte layout. A subsequent single-byte tail can use the same proof when the cursor differs from the limit.

The analysis intersects facts at every incoming edge. It establishes `cursor <= length` before interpreting wrapping subtraction as a distance. A comparison edge can establish a minimum remaining distance for several access widths. Advancing by a literal consumes that much distance, and a join retains the smaller incoming guarantee. A call that can change one of these values invalidates the affected facts on both exits. Stores still test whether their value fits the element. The Lean theorem connects every admitted check to the extent of the byte view at the corresponding reference-machine instruction. [Analysis](../../../Vive/Core/RemainingPlan.lean) · [Reference proof](../../../Vive/Core/RemainingBounds.lean) · [Executable examples](windows.vive)

A limit can also be a copied length or the shorter of a measured length and another unsigned value. Scalar upper bounds relative to the view pass through copies and unsigned comparison edges, then intersect at joins. A known zero cursor survives unrelated assignments, so zero initialization may precede selection of the limit. Replacing a scalar clears its upper bound; a call that may replace the view clears all its bounds on either exit. [Selected and replaced limits](limits.vive) exercise the reads and the refused paths.

Before solving a candidate, discovery checks whether its limit is reachable from a length measurement of that view through register copies and register-to-register comparisons. This graph is built once, and a depth first worklist computes reachability once per accessed view. It deliberately ignores control flow, writes and refusal; the certificate solver decides every admitted access.

## The existing PNG encoder

The encoder copies each ordinary row eight bytes at a time, then finishes with single bytes. It measures its source. Its destination can be shorter, so each destination store retains its check and a refusal preserves preceding writes. Of 1,655 compiler requests on 252 FFmpeg and DefraDB source files at `d05223aa`, both compilers agreed on all 1,129 refusals and all 526 successful exports. The sole changed C export was `png_encode_row`. [Encoder](../../../../ports/ffmpeg/png_encode.vive)

We measured the private copy using an exported wrapper and the complete public row separately. The wrapper adds a byte count on success. The Rust and C++ controls implement its same checked ABI and the original partial writes on refusal, using a bulk copy for the committed prefix. Their results and entire mutable buffers matched the reference cases. The public row comparison ran the two Vive compilers on the original export.

| 4,096–4,111 byte copy | Parent Vive | New Vive | Rust | C++ |
| --- | ---: | ---: | ---: | ---: |
| Clang 18.1.3 | 456–500 ns | 362–368 ns | 36 ns | 35 ns |
| GCC 13.3.0 | 284–364 ns | 223–364 ns | 44 ns | 42 ns |

The private copy improved at all 12 Clang size/placement combinations. With GCC it improved at eight, regressed at three and had one paired interquartile range crossing one. Rows of 1–16 bytes took 6.0–6.8 ns in Vive and 7.0–9.4 ns in the native controls. On the complete PNG row, four Clang cells improved and one regressed. Three GCC cells regressed. The remaining complete-row cells crossed one. End-to-end encoding time was not measured. [Per-cell medians](native-cells.tsv) · [Paired ratios](native-ratios.tsv)

All four private arms ran on the same f89 host and logical CPU 90, with the entry address placed at residues 0, 16 and 32 modulo 64. Each cell ran all 24 launch orders twice. Each public-row cell had 24 pairs in each order. The clocks recorded 6,912 timed processes and 144 warmups. Every group agreed on its output digest. The host was shared. [Timing driver](measure.py) · [Private loop clock](clock.c) · [Complete row clock](row_clock.c)

Across eight cases with 18 balanced pairs per case, the geometric mean of paired compiler wall-time ratios was 0.990 for Vive emission, 1.003 for Clang object generation and 1.007 for GCC object generation. The synthetic two-byte fill took 6.8% longer to compile with Clang and 13.8% longer with GCC. The private PNG copy took 2.3% and 6.3% less time respectively. [Compiler cells](compiler-cells.tsv)

## Reproduce

From the Core directory, run `lake build` and `python3 bench/optimizer/remaining-bounds/check.py --work /tmp/vive-remaining-ref --png ../ports/ffmpeg/png_encode.vive`. Add `--cc clang-18` or `--cc gcc-13` and select a fresh working directory for each native run. The Core machine matched 1,154 store, call and wrapping-subtraction frames and 94 real copy frames. Each C compiler matched the same inputs at three unaligned placements, including the complete source, destination, result word and surrounding canaries. The final GCC ASan/UBSan encoder matched FFmpeg 8.1.1 and an independent scanline model on 130 images, passed 78 FATE encodes and preserved nine refusals.

For timing, run `measure.py build clang-18 copy`, then `qualify` and `time` with the same toolchain, suite and output directory. Supply `--parent-core`, `--candidate-core`, `--png`, `--out` and a coordinated `--cpu` for the timed phase. Repeat for `gcc-13` and for the `row` suite. The driver checks the actual linked entry placements and keeps per-child commands, affinity, status, clocks and output.
