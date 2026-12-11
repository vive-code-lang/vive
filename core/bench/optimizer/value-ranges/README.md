# Ranges for checked word loads and stores

The Core compiler can remove a word load or store guard when the program has already established that its cursor is below the current storage length. A length read can establish the limit directly. For loops with several independent limits, the compiler can also test those limits at entry and compile a version that uses ordinary C loads and stores.

A certificate tracks one storage slot, cursor and exclusive limit. The transfer rules record which of those observations survive each instruction. A successful unsigned comparison establishes the cursor bound. Writing a word to an owner preserves its extent. A call can replace every argument on either return edge, including an argument that names an owner. The reference proof uses the interpreter's actual argument moves and ordered return writes. At a join the compiler retains only facts established by every predecessor. An unmodelled instruction clears its facts. [Analysis](../../../Vive/Core/RangeFacts.lean) · [Reference load and store proofs](../../../Vive/Core/RangeHistory.lean)

The [bounds search](../../../Vive/Core/Range/Search.lean) considers up to eight cursor relations in a procedure with at most 96 instructions and 32 slots. It generates a second body only when at least two distinct entry bounds justify useful loop checks. If every test uses the same limit slot, a failed test falls through to the original checked body. With distinct limits the compiler outlines that body to keep the valid merge loop small. That matters when a loop has already stored one output before a second output refuses the same element. The compiler also uses the [shrinking-window analysis](../span-window/README.md) for loops that recompute their midpoint.

A private checked body takes an incoming word by value when every instruction preserves its slot. That lets a long refusal path keep loop bounds in registers. The range analysis and the choice of parameters share one description of which slots an instruction may write on each exit. A move changes both slots. Division by zero and an out-of-range table lookup preserve their outputs. A call can replace any of its arguments on either return. An operation with unknown effects keeps all parameters by reference. The proof follows the original frame through ordinary instructions and nested calls, including whether each slot is occupied. [Word input proof](../../../Vive/Core/WordInputs.lean)

The fixtures exercise two different caller boundaries. `walk.vive` observes the stores that precede a refusal, including when a nested call changes a cursor, limit or owner. `split.vive` writes tag and payload columns in order. Its complete export allocates and fills the input, runs the transform, reads both outputs into a digest and releases its owners. The already-owned measurement calls the generated internal worker through the same clock for each implementation. It checks both columns after timing, including the last tag when the payload column ends first.

`interleave.vive` advances two independent input cursors. Its driver folds the final middle word and every output cell into the result, including partially written outputs. It also exercises an in-place table lookup, two division outputs and the occupied word moved into a temporary. `measure_merge.py` calls the real stable-sort merge with physically short source, destination or record allocations and checks status and every destination word against an independent merge.

Run from `core/` with built parent and candidate compilers.

```sh
CC=gcc python3 bench/optimizer/value-ranges/check.py --compiler .lake/build/bin/nativeC
CC=gcc python3 bench/optimizer/value-ranges/check_interleave.py --compiler .lake/build/bin/nativeC
CC=clang CXX=clang++ RUSTC=/usr/local/bin/rustc \
  python3 bench/optimizer/value-ranges/measure.py --parent /path/to/before/nativeC \
  --candidate /path/to/after/nativeC --parent-revision BEFORE --candidate-revision AFTER \
  --cpu CPU --out /tmp/vive-column-results
CC=clang CXX=clang++ RUSTC=/usr/local/bin/rustc \
  python3 bench/optimizer/paired_algorithms.py --workload stable --parent /path/to/before/nativeC \
  --candidate /path/to/after/nativeC --parent-revision BEFORE --candidate-revision AFTER \
  --cpu CPU --out /tmp/vive-sort-results
```

## Native measurements

The baseline is `8de2253`. Revision `4026d0c` added the range proofs and always outlined a checked fallback. Revision `90b92d2` keeps the checked body inline when all guards test the same limit. All three used the same Vive programs, runtime, clock and native flags. The Rust and C++ column controls explicitly compute a common prefix and write the final tag when the payload is short. The Vive source expresses the three fallible operations in their original order. [Vive](split.vive) · [Rust](split.rs) · [C++](split.cpp)

The table gives median time in nanoseconds and the median candidate/baseline time ratio over 30 paired blocks. Each of the five implementations occupied every position six times. The owned short case gives the payload column half the requested capacity. The complete overrun requests one word beyond three equal-length columns. Its time includes allocations, initialization, the transform, digest and release. Every complete invocation checks its status. The clock compares its accumulated digest with the independent model. The owned clock validates the final contents of both columns. Timing and allocation auditing used separate executables. [2,700 observations](results/columns.tsv) · [120 allocation audits](results/column-allocations.tsv) · [Environment and symbol sizes](results/column-environment.json)

| Boundary and input | Words | Baseline ns | Outlined ns | Fixed ns | Fixed / baseline [IQR] | Fixed / Rust | Fixed / C++ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Owned, full | 32 | 14.31 | 6.72 | 5.70 | 0.398 [0.397, 0.399] | 0.997 | 0.944 |
| Owned, half limit | 32 | 11.97 | 4.13 | 3.50 | 0.293 [0.292, 0.297] | 0.915 | 0.927 |
| Owned, short payload | 32 | 4.75 | 17.91 | 4.76 | 1.002 [0.998, 1.005] | 1.244 | 1.199 |
| Owned, full | 4,096 | 2,150 | 2,172 | 2,165 | 0.998 [0.973, 1.006] | 1.008 | 0.955 |
| Owned, short payload | 4,096 | 463 | 1,953 | 485 | 1.066 [0.933, 1.127] | 0.937 | 0.850 |
| Owned, short payload | 131,072 | 53,522 | 70,407 | 54,875 | 1.011 [0.974, 1.067] | 0.986 | 1.008 |
| Complete, full | 32 | 136.79 | 138.81 | 136.14 | 0.991 [0.974, 1.014] | 1.096 | 1.567 |
| Complete, overrun | 4,096 | 13,450 | 15,651 | 13,102 | 0.988 [0.969, 1.006] | 0.992 | 0.961 |
| Complete, full | 131,072 | 982,549 | 992,394 | 984,928 | 1.008 [0.977, 1.050] | 1.010 | 0.787 |

The fixed 4,096-word short case beat the outlined version in all 30 blocks and the baseline in 13. At 32 words, the full transform beat the baseline in 29 blocks and the short payload was slower than Rust in all 30. Every nonempty complete column case made three allocations and three frees in each implementation. The emitted public function grew from 1,104 to 1,424 bytes. The optimized owned-worker bridge grew from 363 to 804 bytes. All native measurements used an Intel Xeon Platinum 8573C with Clang 18.1.3 and Rust 1.88 targeting x86-64-v3.

### Stable sort

Stable sort traverses two runs of a permutation and merges their indices. Its input cursors have distinct end points. The guarded body removes four source-load checks. The output stores still check their independently advanced cursor. The complete benchmark allocates records and payloads, computes a digest of sort order and payload identity, and releases the records. The driver checks the digest against an independent stable sort. Each method ran eight calls per block in 24 paired blocks. The C emitted for this export is byte-identical in `4026d0c` and `90b92d2`. [384 observations](results/sort.tsv) · [16 allocation audits](results/sort-allocations.tsv) · [Environment and symbol sizes](results/sort-environment.json)

| Keys | Input | Baseline µs | Fixed µs | Fixed / baseline [IQR] | Fixed / Rust [IQR] | Fixed / C++ [IQR] |
|---:|---|---:|---:|---:|---:|---:|
| 4,096 | Mixed | 213.63 | 198.98 | 0.924 [0.908, 0.949] | 1.217 [1.193, 1.238] | 0.881 [0.849, 0.902] |
| 4,096 | Sorted | 107.91 | 106.52 | 1.001 [0.980, 1.026] | 0.973 [0.956, 0.996] | 0.572 [0.560, 0.585] |
| 65,536 | Mixed | 4,847.29 | 4,482.41 | 0.931 [0.888, 0.948] | 1.457 [1.398, 1.510] | 1.063 [1.027, 1.079] |
| 65,536 | Sorted | 1,747.04 | 1,798.83 | 1.005 [0.965, 1.075] | 1.015 [0.963, 1.064] | 0.527 [0.514, 0.544] |

Mixed inputs beat the baseline in 21 of 24 blocks at 4,096 keys and 23 at 65,536. Rust beat Vive in every mixed block at both sizes. For mixed 65,536 keys the individual medians were 3.068 ms for Rust and 4.240 ms for C++. The Vive public entry grew from 1,486 to 1,502 bytes, plus a 335-byte standalone checked helper.

A separate diagnostic directly called the internal merge with two independent scalar limits. Its four arms were the pre-range code, the released outlined body, forced inline, and an experimental copy of two owner descriptors. With a source one word shorter than the requested end, the released path took 5.57 µs versus 4.80 µs before range analysis at 4,096 words, a paired ratio of 1.169 [1.127, 1.231]. At 32 words it took 51.3 versus 37.5 ns. An immediately invalid 32-word request took 5.12 versus 2.77 ns. With valid 4,096-word input, the outlined merge took 3.82 versus 4.94 µs. Each arm checked the expected written prefix and status outside the timer. These are private-helper measurements with synthetic input. [960 diagnostic observations](results/merge-refusal.tsv)

### Compiler and correctness

The proof build completed 294 targets. Its audit checked 4,644 declarations. The effectful range fixture matched its independent model in 880 native and 180 reference calls. The column worker passed 185 exact-extent cases each under GCC ASan/UBSan and Clang O3-LTO, including limits of zero and `UINT64_MAX`. The independent stable-sort tests checked 296 owning sorts and 20 denied allocations. At the two real Rust database adapter boundaries, the native limit and cursor exports emitted identical C across all three compilers.

Across 522 compilation requests from 139 existing programs and the database adapters, the baseline and fixed compiler agreed on status and diagnostics. Fourteen C outputs changed, including stable sort and thirteen exports that use statically proven bounds. The 350 rejected requests were identical. The outlined and fixed compilers produced identical output on all 522 requests. The new column fixture separately exercises the layout change. The frozen compiler, runtime, library and build inputs were compared with revision `90b92d2`.

Cold compiler wall time on CPU 88 increased from 9.22 to 9.59 ms for the sort export, with a median paired ratio of 1.043 [1.010, 1.058]. Across the twelve entries, the median paired ratios ranged from 1.009 to 1.043. [576 compiler observations](results/compile.tsv)

Use `--previous /path/to/4026/nativeC --previous-revision 4026d0c` with the column command above to reproduce the five-method comparison.

## Immutable words in checked fallbacks

Revision `2d2beff` changes three scalar parameters of stable sort’s private checked merge. Across 572 compile and export requests on 149 existing programs, the two compilers produced the same 393 refusals and 178 identical successful outputs. Only `stable_run` emitted different C. This comparison includes the Rust database limit and backward-cursor adapters. The new interleave fixture independently compared caller-visible cursors and every output word on 5,132 native calls and 272 interpreter calls with each of GCC and Clang. The release built 298 targets and audited 4,681 declarations.

Each row below compares the published compiler with parent `d7065f4`. The individual timings are medians. The ratios are medians and interquartile ranges of the 24 paired blocks. The merge worker uses a separately allocated record vector, source and destination. The complete sort uses mixed owning records and checks the final digest. [720 merge observations](results/word-inputs/merge.tsv) · [384 complete-sort observations](results/word-inputs/sort.tsv) · [Allocation counts](results/word-inputs/sort-allocations.tsv)

| Workload | Parent | Candidate | Candidate / parent |
| --- | ---: | ---: | ---: |
| 32 words, last source word missing | 50.65 ns | 42.63 ns | 0.834 [0.828, 0.842] |
| 4,096 words, last source word missing | 5.503 µs | 5.034 µs | 0.938 [0.869, 0.947] |
| 4,096 words, complete merge | 3.850 µs | 3.884 µs | 1.004 [1.000, 1.079] |
| 4,096 words, short destination | 1.926 µs | 1.963 µs | 1.070 [1.005, 1.082] |
| 4,096 words, short record vector | 3.584 µs | 3.877 µs | 1.077 [1.000, 1.086] |
| 4,096 mixed keys, complete sort | 203.1 µs | 202.2 µs | 0.989 [0.964, 1.008] |
| 65,536 mixed keys, complete sort | 4.418 ms | 4.373 ms | 0.983 [0.959, 1.021] |

The 4,096-word late refusal was faster than its parent in 22 of 24 blocks, but still took 1.144 times the earlier pre-range compiler `8de2253` by paired median. At 65,536 mixed keys Rust took 3.054 ms and C++ 4.271 ms. The paired Vive ratios were 1.432 [1.416, 1.469] against Rust and 1.027 [1.003, 1.056] against C++. Compiling `stable_run` took 9.12 ms for the parent and 9.10 ms for the candidate. Across thirteen exports and programs, median paired wall-time ratios ranged from 0.980 to 1.026. [624 cold compiler observations](results/word-inputs/compile.tsv)

Use `922da385` for the workload and its DefraDB inputs. Run these commands in its `core/` directory with the three compilers built from the revisions above. The recorded runs used logical CPU 68, Clang 18 and rustc 1.88 on x86-64-v3. [Merge environment](results/word-inputs/merge-environment.json) · [Sort environment and symbols](results/word-inputs/sort-environment.json)

```sh
python3 bench/optimizer/value-ranges/measure_merge.py --pre "$PRE" --pre-revision 8de2253 \
  --parent "$PARENT" --parent-revision d7065f4 --candidate "$CANDIDATE" --candidate-revision 2d2beff \
  --cpu 68 --out /tmp/vive-word-merge
python3 bench/optimizer/paired_algorithms.py --workload stable \
  --parent "$PARENT" --parent-revision d7065f4 --candidate "$CANDIDATE" --candidate-revision 2d2beff \
  --cpu 68 --out /tmp/vive-word-sort
python3 bench/optimizer/value-ranges/measure_compile.py --parent "$PARENT" --candidate "$CANDIDATE" \
  --cpu 68 --out /tmp/vive-word-compile.tsv
```
