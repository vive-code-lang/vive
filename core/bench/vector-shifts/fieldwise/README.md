# Native vector recovery

Core `e293808d60be2a2c77e47db545dfdb3cb32e5681` runs the actual checked Vive vector procedures. Removal takes the tail and carries it backward through the suffix. The compiler lowers each exchange or swap recursively into scalar field transfers, avoiding a temporary whole record. This is general instruction lowering; there is no vector-loop recognition or replacement C algorithm. Every original bounds guard remains.

Ordered edits take 58–72% less elapsed time than the unoptimized ordinary-source compiler, but remain 3–7% above Rust in this cohort. Swap edits take 4–6% less time than Rust. These measurements do not establish general Rust parity or DefraDB application performance.

Each timed call constructs records and their owned payloads, performs up to 64 edits, folds the entire final order, and destroys every payload. All inputs are constructed inside the call. The workload, Rust/C++ controls, digest oracle and clock are unchanged from the [ordinary-source regression](../source-loops/README.md). Each of 24 blocks uses a different four-arm order; all 768 timing rows pass the independent digest checks.

| Edits | Records | Positions | Ordinary fc13 | Rust | C++ |
| --- | ---: | --- | ---: | ---: | ---: |
| ordered | 4096 | front | 0.276 [0.270, 0.317] | 1.073 [1.044, 1.092] | 0.746 [0.710, 0.791] |
| ordered | 4096 | permuted | 0.382 [0.369, 0.455] | 1.050 [1.010, 1.082] | 0.677 [0.664, 0.768] |
| ordered | 65536 | front | 0.275 [0.270, 0.313] | 1.057 [1.026, 1.073] | 0.686 [0.677, 0.742] |
| ordered | 65536 | permuted | 0.421 [0.417, 0.438] | 1.026 [0.987, 1.054] | 0.680 [0.665, 0.705] |
| swap | 4096 | front | 0.996 [0.901, 1.029] | 0.950 [0.901, 0.982] | 0.892 [0.864, 0.938] |
| swap | 4096 | permuted | 0.990 [0.953, 1.002] | 0.937 [0.920, 0.966] | 0.894 [0.876, 0.921] |
| swap | 65536 | front | 0.979 [0.946, 1.050] | 0.943 [0.915, 0.965] | 0.925 [0.882, 0.970] |
| swap | 65536 | permuted | 1.003 [0.982, 1.053] | 0.959 [0.909, 0.975] | 0.926 [0.891, 0.963] |

Each entry is current Vive elapsed time divided by its control. Brackets contain inclusive quartiles of 24 paired ratios, not confidence intervals. This Apple M5 Max run used macOS arm64, Apple Clang 21 `-O2` and Rust 1.96 optimization level 2, without LTO or CPU pinning. This task ran no build or test concurrently with timing; the host remained shared. Sanitizers were used separately, not in timing binaries.

The previous arm reuses the exact generated C and kernel objects from `fc13a806f2e139e56b1dc24483f4a70fee47eedb`, linked to the same freshly compiled clock. It does not use that earlier run's own historical C-substitution arm. The guarded retained-artifact runner rejects an output directory equal to the prior directory before writing. Both complete command journals and generated C/objects are retained in the review packet; the raw timing and environment files here are unchanged exports of this run.

The combined source passed all 35 Core conformance fixtures, 23 oracle inputs, two native storage programs and four native Rust-host inputs. Separate sanitizer runs passed 710 original-pointer traces, 480 dual-owner allocation histories and 30 nested record/descriptor cases, with reference counterparts. These finite tests and independent source reviews preserve the distinction between modeled safety and trusted native rendering.

[Raw timings](timings.tsv) · [Toolchains and source revisions](environment.json) · [Paired ratios](summary.json) · [Runner](../compare.py)

Reproduce after building the current Core and retaining a prior `compare.py` output:

```sh
CC=clang CXX=clang++ RUSTC=rustc PYTHONPATH=core/bench/vector-shifts \
  python3 -S core/bench/vector-shifts/compare.py \
  --out /tmp/vive-fieldwise --previous-artifacts /path/to/fc13-output \
  --previous-revision fc13a806f2e139e56b1dc24483f4a70fee47eedb \
  --source-revision e293808d60be2a2c77e47db545dfdb3cb32e5681 --repeats 4
```
