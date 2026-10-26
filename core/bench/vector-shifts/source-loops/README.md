# Ordinary-source vector performance

Core `fc13a806f2e139e56b1dc24483f4a70fee47eedb` removes the algorithm-specific C replacements. These measurements execute the actual checked vector loops. Ordered edits are slower than the prior C-substitution compiler and Rust; the correction has not recovered their performance.

Each sample constructs the records and their owned payloads, performs up to 64 edits, folds the final sequence, and destroys it. Inputs are created inside the timed call. All four arms passed the independent sequence/digest checks, including small and large inputs. Every one of the 24 arm orders occurs once per case; each sample contains four complete lifecycles. This is the existing vector workload, not DefraDB.

| Edits | Records | Positions | Prior compiler | Rust | C++ |
| --- | ---: | --- | ---: | ---: | ---: |
| ordered | 4096 | front | 3.933 [3.884, 4.012] | 3.872 [3.685, 3.962] | 2.670 [2.592, 2.745] |
| ordered | 4096 | permuted | 2.868 [2.782, 2.946] | 2.734 [2.569, 2.819] | 1.795 [1.756, 1.858] |
| ordered | 65536 | front | 3.894 [3.700, 3.915] | 3.849 [3.792, 3.909] | 2.505 [2.461, 2.551] |
| ordered | 65536 | permuted | 2.469 [2.420, 2.489] | 2.384 [2.243, 2.434] | 1.574 [1.550, 1.592] |
| swap | 4096 | front | 1.001 [0.961, 1.057] | 0.975 [0.916, 1.012] | 0.914 [0.868, 0.961] |
| swap | 4096 | permuted | 1.006 [0.943, 1.059] | 0.971 [0.925, 1.003] | 0.925 [0.867, 0.963] |
| swap | 65536 | front | 1.001 [0.979, 1.033] | 0.953 [0.932, 0.996] | 0.909 [0.867, 0.945] |
| swap | 65536 | permuted | 0.989 [0.965, 1.019] | 0.939 [0.885, 0.971] | 0.917 [0.894, 0.961] |

Ratios are current Vive time divided by each control; brackets contain inclusive quartiles of 24 paired ratios, not confidence intervals. All 768 timing rows passed their digest checks. The run used Apple M5 Max, macOS arm64, Clang 21 `-O2` and Rust 1.96 optimization level 2, without LTO or CPU pinning. No build or test suite from this task ran during timing; the host was otherwise shared. Allocation/refusal/ownership checks ran separately under sanitizers and are not instrumented into these timing binaries.

The prior compiler executable and runtime headers were retained from `00f9b0215ad8bffc90def27bb54fe9c3012fb82f`. Its vector library bytes match that Git revision. Its C substitution is intentionally retained only as a historical control. The current compiler is the frozen `fc13a806` build; later documentation and unrelated commits did not change it. The earlier interrupted trial is excluded.

[Raw timings](timings.tsv) · [Toolchains and source revisions](environment.json) · [Paired ratios](ratios.json) · [Exact runner](../compare.py)

Reproduce from the repository root with the earlier Core built separately:

```sh
CC=clang CXX=clang++ RUSTC=rustc PYTHONPATH=core/bench/vector-shifts \
  python3 -S core/bench/vector-shifts/compare.py \
  --out /tmp/vive-source-loops --previous-core /path/to/prior/core \
  --previous-revision 00f9b0215ad8bffc90def27bb54fe9c3012fb82f \
  --source-revision fc13a806f2e139e56b1dc24483f4a70fee47eedb --repeats 4
```
