# Fixed-index word reads on x86-64

The compiler coalesces the five field reads in DefraDB’s limit action and the four in its backward cursor. Both leaves improved at all three matched entry addresses. A 19-read program that repeatedly assigns the same variable took less than half the parent time on a full input at every placement. On an empty input the same program regressed.

## Native time

Each entry below is the median ratio of candidate to parent elapsed time within 32 paired trials. Brackets show the middle half of those ratios. The three columns give the public function’s address modulo 64. An unchanged 4,096-word lower-bound search and the five-word reader with distinct failure handlers serve as controls.

| Program | Words | 0 | 16 | 32 |
|---|---:|---:|---:|---:|
| limit | 5 | 0.778 [0.741, 0.818] | 0.809 [0.730, 0.856] | 0.785 [0.737, 0.817] |
| cursor | 4 | 0.913 [0.882, 0.968] | 0.915 [0.892, 0.941] | 0.938 [0.904, 0.962] |
| many | 0 | 1.154 [1.103, 1.172] | 1.077 [1.058, 1.164] | 1.167 [1.080, 1.206] |
| many | 3 | 0.737 [0.723, 0.843] | 0.826 [0.777, 0.933] | 0.741 [0.707, 0.800] |
| many | 15 | 0.486 [0.474, 0.538] | 0.508 [0.481, 0.519] | 0.429 [0.407, 0.465] |
| many | 16 | 0.481 [0.453, 0.536] | 0.444 [0.409, 0.480] | 0.384 [0.363, 0.399] |
| many | 17 | 0.515 [0.482, 0.538] | 0.480 [0.440, 0.574] | 0.397 [0.384, 0.413] |
| many | 18 | 0.438 [0.427, 0.467] | 0.426 [0.406, 0.457] | 0.376 [0.359, 0.408] |
| many | 19 | 0.479 [0.462, 0.519] | 0.441 [0.424, 0.499] | 0.386 [0.357, 0.414] |
| many | 31 | 0.483 [0.454, 0.516] | 0.451 [0.425, 0.476] | 0.400 [0.378, 0.421] |
| either | 5 | 1.008 [0.977, 1.046] | 1.001 [0.963, 1.041] | 0.996 [0.965, 1.023] |
| lower | 4096 | 0.997 [0.969, 1.000] | 0.996 [0.933, 1.005] | 0.999 [0.995, 1.015] |

The empty 19-read case rose from 4.08 to 4.71 ns at residue 0, 4.07 to 4.38 ns at residue 16, and 3.76 to 4.38 ns at residue 32. The generated public function shrank from 326 to 129 bytes. The limit and cursor shrank from 150 to 141 bytes and from 155 to 149 bytes. The lower-bound function stayed at 146 bytes.

The first prototype also grouped loads with distinct failure handlers. On five words, its mixed-entry reader took 1.662, 1.700 and 1.778 times the parent at the three placements. Its largest index is six, so the added success path could never run on that input. The published selector keeps that reader’s original 271-byte function. All parent and candidate C for that reader are identical.

## Rust and C++ controls

These medians are nanoseconds per call in a separate cross-language run. The checked controls apply the same pointer, extent and overlap checks at the public boundary. The Rust and C++ columns receive validated pointers. The copy arm uses the previous allocating query implementation. Scalar passes the fixed fields individually. Address matching applies to the parent/candidate experiment above.

| Program | Words | Vive span | Vive scalar | Vive copy | Rust | Checked Rust | C++ | Checked C++ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| limit | 5 | 3.72 | 2.25 | 32.19 | 2.45 | 4.08 | 2.17 | 3.41 |
| cursor | 4 | 3.69 | 2.56 | 38.28 | 2.15 | 3.31 | 2.65 | 3.35 |
| lower | 65,536 | 33.37 | — | — | 31.34 | 33.17 | 42.99 | 43.19 |
| upper | 65,536 | 38.18 | — | — | 35.27 | 37.62 | 51.03 | 52.40 |
| binary | 65,536 | 44.51 | — | — | 42.16 | 43.92 | 55.77 | 54.25 |

The Vive span used zero allocations in all eleven audited shapes. For each fixed query the copy arm allocated and freed once per call. Ordinary Rust and C++ scalar controls were faster on both fixed queries. Among controls applying the full host checks, Vive beat Rust on limit and trailed Rust on cursor. Checked C++ was faster on both. The database test suite establishes functional compatibility. These times measure leaf calls.

## Compiling ordinary programs

Across 22 requests, each with 24 interleaved pairs of fresh compiler processes, all 22 wall-time interquartile ranges included 1. The median of the 22 per-request median ratios was 1.010. Two views had the largest median increase (1.032). The full 67-read fixture was 1.007. In the earlier table-based prototype, five unchanged programs had 2–5% higher median compile times, with interquartile ranges above 1. The shipped compiler discovers runs during ordinary emission.

## Reproduction and evidence

Source is `9187b7a309ace55a2106b0c3e74b80286f634c8a`, parent `fe16c8de79261f95a8c395a67ffd99f0879c7580`. Both were rebuilt from Git. Lean checked 5,181 declarations for the candidate and 5,158 for the parent. All 803 existing requests across 208 source files retained their status, output and diagnostics. The two actual borrowed query entries and nine directed fixtures were checked separately. GCC 13 and Clang 18 at O3, plus both ASan/UBSan profiles, each passed 1,071 protected-page calls per compiler. The reference interpreter passed 1,049 cases on each revision. A follow-up replay matched native and reference input words across the corresponding cases. The protected-page matrix also exercises 22 additional 19-read inputs. A separate 17/33/35-read suite exercised 3,378 calls per arm/profile on unchanged distinct-handler fallback code.

The candidate Rust integration on DefraDB `76e33a0` passed 648 query library tests and 12 node integration tests. A separate grid compared the Rust policy with the Vive entry and adapter on 768 limit inputs and 180 cursor inputs, including 72 invalid cursor states.

The fixed-read timing driver used f89 CPU 68, Clang 18.1.3 at `-O3 -march=x86-64-v3`, 32 alternating pairs per workload/placement, and 32,768–131,072 calls per observation. All 2,496 paired digests agreed. The published binaries supplied all 42 address/size readings. The cross-language run used the same CPU and target, Clang++ 18.1.3 and Rust 1.88.0. Each query shape had 28 balanced seven-arm blocks and each search shape had 30 five-arm blocks. Compiler wall times include process startup.

[Native timings](results/native.tsv) · [Addresses and sizes](results/layout.tsv) · [Native environment](results/native.json) · [Cross-language timings](results/controls.tsv) · [Allocation audit](results/allocations.tsv) · [Control environment](results/controls.json) · [Compile time and RSS](results/compile.tsv)
