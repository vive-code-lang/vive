# Required word spans on x86-64

The compiler inferred a minimum of five words for the DefraDB limit policy and four words for the backward cursor. The complete cursor frame took 12–16% less time at the three matched entry placements. The complete limit frame took 8–10% less time at two placements and had a ratio of 0.996 with an interquartile range spanning 1 at the third. An empty input to the 19-read program took roughly half the parent time. An empty cursor at residue 32 regressed.

## Paired native calls

Entries are median candidate/parent elapsed-time ratios across 32 alternating pairs. Brackets give the middle half of the ratios. Columns identify the public function’s address modulo 64. Lower ratios are faster. The limit policy needs five words and the cursor four. The 19-read program recovers its last readable word.

| Program | Words | 0 | 16 | 32 |
|---|---:|---:|---:|---:|
| limit | 0 | 0.643 [0.602, 0.695] | 0.685 [0.643, 0.724] | 0.816 [0.750, 0.821] |
| limit | 1 | 0.637 [0.600, 0.664] | 0.651 [0.641, 0.698] | 0.745 [0.692, 0.774] |
| limit | 4 | 0.643 [0.602, 0.678] | 0.659 [0.637, 0.693] | 0.745 [0.692, 0.810] |
| limit | 5 | 0.916 [0.862, 0.942] | 0.996 [0.931, 1.064] | 0.900 [0.871, 0.951] |
| cursor | 0 | 1.000 [0.966, 1.039] | 1.000 [0.989, 1.153] | 1.125 [1.109, 1.192] |
| cursor | 1 | 1.000 [0.987, 1.119] | 1.000 [1.000, 1.166] | 1.034 [1.000, 1.116] |
| cursor | 3 | 1.000 [0.955, 1.147] | 1.060 [1.000, 1.166] | 1.042 [0.983, 1.150] |
| cursor | 4 | 0.876 [0.849, 0.893] | 0.880 [0.835, 0.936] | 0.836 [0.812, 0.897] |
| many | 0 | 0.492 [0.468, 0.533] | 0.571 [0.556, 0.600] | 0.555 [0.503, 0.590] |
| many | 15 | 0.808 [0.786, 0.842] | 0.786 [0.786, 0.799] | 0.940 [0.908, 1.000] |
| many | 19 | 0.786 [0.782, 0.822] | 0.786 [0.754, 0.812] | 0.917 [0.888, 0.931] |
| either | 5 | 0.756 [0.736, 0.789] | 0.923 [0.872, 0.958] | 0.817 [0.802, 0.831] |
| lower | 4096 | 0.999 [0.995, 1.005] | 0.996 [0.972, 1.002] | 1.000 [0.996, 1.005] |

For the empty 19-read case the three medians went from 5.01 to 2.45, 4.52 to 2.67, 4.52 to 2.50 ns. For the empty cursor they went from 3.01 to 3.01, 3.01 to 3.01, 2.67 to 3.01 ns. The full cursor’s public text shrank from 149 to 139 bytes, the limit from 141 to 128, and the 19-read program from 129 to 120. The unchanged dynamic search remained at 146 bytes.

## Rust and C++ controls

This separate run measured nanoseconds per call. The checked controls receive the same pointer, length and overlap checks as the public Vive entry. The other Rust and C++ controls receive validated inputs. Scalar passes the individual fields. Copy uses the port’s older allocating implementation. Only the paired Vive experiment above matches code addresses.

| Program | Words | Vive span | Vive scalar | Vive copy | Rust | Checked Rust | C++ | Checked C++ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| limit | 5 | 3.52 | 2.39 | 33.28 | 2.50 | 4.24 | 2.31 | 3.49 |
| cursor | 4 | 3.19 | 2.64 | 39.11 | 2.16 | 3.35 | 2.70 | 3.48 |
| lower | 65,536 | 34.72 | — | — | 33.41 | 34.56 | 45.49 | 45.41 |
| upper | 65,536 | 39.78 | — | — | 36.69 | 39.76 | 52.71 | 55.16 |
| binary | 65,536 | 46.39 | — | — | 43.90 | 45.44 | 58.42 | 55.02 |

Vive was faster than both checked controls on cursor. On limit it was faster than checked Rust and within 0.04 ns of checked C++. The validated-input Rust and C++ controls were faster on both fixed queries. Every Vive span arm recorded zero allocations over 1,024 calls. Each fixed copy arm made 1,024 allocations and frees. The timings cover direct native calls. Database node lifecycles, storage, and complete queries are outside the timing region.

## Compiler and behavior

The compiler timing run covered 23 requests in 24 interleaved blocks. The geometric mean wall-time ratio across all 552 pairs was 0.992. The median of the per-case medians was 0.989. 22 of 23 per-case interquartile ranges included 1. These times include process startup.

Both compiler revisions accepted or rejected all 837 baseline requests identically. Of these, 569 were unchanged rejections and 261 emitted identical C. The seven other successes differed only in their public span guards. Both real borrowed query entries are in this comparison. Separate tests exercised a word span in a later argument position, an earlier write to a mutable byte view, invalid counts and aliases, recovery on short input, and a maximum literal index.

Both revisions passed 130 reference cases and 139 protected native calls per GCC/Clang O3 and ASan/UBSan profile. The candidate also passed 416 count and alignment checks per profile. Its existing suites passed 1,049 reference and 1,071 guarded fixed-read cases, 13,065 search calls, and 16,723 typed-slice histories. The actual Rust query suite passed 648 library tests, 10 cursor tests and two limit tests. A separate grid covered 768 limit inputs and 180 cursor inputs including 72 invalid cursor states. The native policy has a Rust scalar fallback.

## Reproduction

The measured source was `f9f35e72331160b436a049ac17d3a3bb1e57fd92`, with parent `8c190fcb7a3a4d0e8a8ebe76d0dbdd15892c45ef`. Both were rebuilt from Git. Lean built 325 targets in each and audited 5,220 candidate declarations and 5,193 parent declarations. The native experiment used CPU 68 on f89, Clang 18.1.3 at `-O3 -march=x86-64-v3`, and 32,768–131,072 calls per observation. All 3,072 paired digests agreed. The 42 recorded entry addresses and sizes were read from the actual binaries. The controls used Clang++ 18.1.3 and Rust 1.88.0, with 28 balanced seven-arm blocks per fixed query and 30 five-arm blocks per search shape.

Run the fixed-read timing driver with `--short-frames`, then use `bench/read-span/timing/measure.py` for the language controls and `bench/optimizer/value-ranges/measure_compile.py` for compiler costs. The raw files retain every trial and arm position.

[Native timings](results/native.tsv) · [Addresses and sizes](results/layout.tsv) · [Native environment](results/native.json) · [Cross-language timings](results/controls.tsv) · [Allocation audit](results/allocations.tsv) · [Control environment](results/controls.json) · [Compile time and RSS](results/compile.tsv)
