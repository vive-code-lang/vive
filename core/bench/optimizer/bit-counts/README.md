# Word counts, shift loops and bounded unary reads

Use `clz dst src` or `ctz dst src` on a live 64-bit word to count leading or trailing zero bits. Both return 64 for zero. Literals fold during emission. The destination may be the source. A narrow-word proof can use the result's upper bound of 64. [Core operation](../../../Vive/BitCount.lean) · [Native implementation](../../../runtime/vive_words.h)

The compiler also recognizes an ordinary loop that tests a word for zero, shifts it right by one, adds a constant to a distinct accumulator, and returns to the test. Either order of the two updates is legal. The replacement sets the word to zero and adds its bit length times the increment using wrapping arithmetic. A zero input exits without reading the accumulator. The witness checks the actual control-flow edges. The Lean proof constructs a reference execution to the same exit with the same slot values and memory. Other entries into the loop body retain their original instructions. GCC on x86-64 receives the scalar loop because it already recognizes this recurrence. [Recognizer](../../../Vive/Core/Optimize/ShiftRuns.lean) · [Reference proof](../../../Vive/Core/Optimize/ShiftRunsProof.lean) · [Loop examples](words.vive)

## Two existing workloads

The standard unary reader clips its search once against the available bytes, its zero quota and the largest cursor that can still consume a terminator. It masks the partial first byte, scans big-endian 64-bit blocks, then checks the remaining bytes. The continuation commits available zeros at physical EOF. Refusal preserves the incoming cursor and count. This change uses both the checked word primitive and the new standard-library algorithm. [Reader](../../../std/bit_reader.vive) · [Boundary cases](../../bit-reader/check.py)

The Matroska port computes an integer's binary64 encoding, including round-to-even at a tie. Its unchanged source contains a shift loop used to compute the exponent. Rust and C++ use ordinary numeric casts. This comparison uses the host's default round-to-nearest environment. [Matroska source](https://github.com/vive-code-lang/vive/blob/b91263eab2ac302400ffba1526d2cf1a4a6f7fdd/ports/ffmpeg/mkv_mux/ebml.vive) · [Rust control](ebml/controls.rs) · [C++ control](ebml/controls.cpp)

The entries below are ranges of median nanoseconds per call at three function alignments. Each row compares exports on the same Xeon Platinum 8573C.

| Export and input | C compiler | Prior Vive | New Vive | Rust | C++ |
| --- | --- | ---: | ---: | ---: | ---: |
| Unary, long zero prefix | Clang 18 | 20.91 | 5.32–6.15 | 6.71–6.75 | 4.97–6.11 |
| Unary, long zero prefix | GCC 13 | 21.37–21.42 | 5.97–6.15 | 6.82–6.88 | 6.14–6.43 |
| Unary, short prefix | Clang 18 | 5.24–5.58 | 4.25–4.26 | 5.36–5.38 | 4.18–4.30 |
| Unary, short prefix | GCC 13 | 5.84–6.01 | 4.50–4.56 | 5.49–5.50 | 4.89–4.90 |
| Matroska, wide integers | Clang 18 | 36.36–37.93 | 2.93–3.27 | 1.37–1.67 | 1.36–1.67 |
| Matroska, wide integers | GCC 13 | 2.54–3.16 | 2.54–3.15 | 1.35–1.68 | 1.91–2.15 |

All 24 unary candidate/parent paired interquartile ranges fell below one. The initial Matroska lowering improved all 12 Clang cells. Under GCC four improved, six regressed and two crossed parity. Both GCC versions already emitted `lzcnt`. After retaining GCC's scalar loop, all 12 GCC ranges in the fresh run included one. All 12 Clang ranges again fell below one. Every executable section of the three final GCC candidate binaries equals its parent. Their symbol tables, string tables and build IDs differ. The native cast controls remain faster on this export. [Unary cells](unary-cells.tsv) · [First Matroska run](ebml-prototype-cells.tsv) · [Final Matroska run](ebml-cells.tsv)

Each of the three cohorts used 4,608 timed and 96 warm child processes on logical CPU 66 with its SMT sibling reserved. A timed child executed 1,048,576 calls. Each input shape and alignment saw all 24 four-arm launch orders twice, with matching digests within each group. Reported quartiles describe paired observations. The clocks measure exported functions. Whole-file checks below exercised behavior.

A separate eight-input compile study included the Matroska, FLAC, PNG and DefraDB inputs, along with two ways to compile the unary reader. Across 432 pairs, the geometric means of the paired medians were 1.031 for Vive emission, 1.017 for Clang object compilation and 1.020 for GCC object compilation. Each cell used 18 pairs with nine of each order. Using each compiler's own unary source cost 1.060, 1.127 and 1.105 in these phases. The remaining unary cell gave both compilers the scalar source. [Compiler cells](compiler-cells.tsv)

## Correctness and reproduction

- Core and Clang/GCC native and portable count implementations agreed for 4,472 distinct words, both counts, four loop observations and compile-time literals. Inputs included all power-of-two boundaries and accumulator wrap. The unchanged Matroska port and all native arms matched 8,506 integer-derived binary64 encodings. [Word checks](check.py) · [Matroska checks](ebml/check.py)
- The unary export matched 12,708 independent observations. Each C compiler also matched 50,832 continuation frames. The full FLAC suite compared nine FFmpeg 8.1.1 encoded streams, 93 frames and 160,090 PCM bytes. Its Core replay checked 145 calls, 43 refusals and 14 allocation-denial cases. The sanitized H.264 entropy runner exercised 419 valid and 48,984 truncated exact spans. The muxer checked 80 VINT/ID cases and three laced-file readbacks with stock FFmpeg. On the refreshed FFV1 source, the Clang candidate matched stock FFmpeg across 43 profiles and 258 frames. A separate two-pass case exercised 24 frames. The suite also detected the changed-source mutant.
- The refreshed FFmpeg/DefraDB source sweep at `d05223aa` ran 1,655 compiler requests across 252 files. Both compilers agreed on every status and diagnostic, including 1,129 refusals. Seven of 526 successful outputs changed on common scalar source. Four use FFV1's range-coded symbol exponent and three use Matroska's exponent. Building each compiler with its own reader changed eight additional FLAC/H.264 outputs. Unrelated successful C exports stayed byte-identical. [FFV1 symbol writer](https://github.com/vive-code-lang/vive/blob/babc3a51a4e6151085c54ae27523cb03b9d30867/ports/ffmpeg/ffv1/v3/rac.vive)
- From the Core directory, run `lake build` and `python3 bench/optimizer/bit-counts/check.py --cc clang-18 --lean /path/to/lean`. Repeat with `gcc-13`. The unary and Matroska timing drivers take the shared driver's parent/candidate Core paths, revision labels, output directory, C/C++ compilers, CPU, `--calls 1048576` and `--cycles 2`. For unary, pass a standard-library directory as `--ports`. Each compiler uses its own standard reader. For Matroska, pass the common port's `mkv_mux` directory. [Unary driver](measure_unary.py) · [Matroska driver](ebml/measure.py)
