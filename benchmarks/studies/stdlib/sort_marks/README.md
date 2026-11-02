# Scoped word sorting and owning cached-key sorting

These studies replay nine original sort experiments. Every default runs a real 4,096-word case and checks the original output digest. With compiled providers on the qualification host, the seven scoped-word defaults take 0.45–0.48 s and the two owning defaults take 0.69 s.

```sh
./benchmarks/bench study stdlib-word-sort-current-median-marks
./benchmarks/bench study stdlib-cached-sort-integrated-word-plans
./benchmarks/bench study stdlib-word-sort-oriented-marks -- --list-cases
./benchmarks/bench study stdlib-word-sort-oriented-marks -- --case 65536-4-descending-sort --artifacts /tmp/vive-sort
./benchmarks/bench study stdlib-cached-sort-final-word-plans -- --full --jobs 6
```

The scoped-word panels cover the original median, relative-bounds median, oriented, adaptive typed, typed median, repair and wide treatments. Each full panel crosses 4,096 and 65,536 words with five input patterns, ascending and descending order, and two marked regions. The input patterns are ascending, descending, 97 repeated keys, a scattered permutation, and adjacent swaps every 32 elements. The sort region surrounds the checked sort. The whole region also builds, checks and releases the vector. The original pair is Vive and Rust 1.88. The receiver adds Clang++ and both shipping Vive issuers on the same fixed source.

The owning panels run the selected generic word provider, predecessor generic and word providers, Rust 1.88 and Clang++ on seven original cached-key shapes. They also build the selected provider with both shipping compilers. The marked interval starts after constructing the owning parent and includes the cached-key child sort. The witness covers the complete returned sequence.

The original word reports name the library source. The receiver reconstructs that source from Git and selects the historical renderer against its two original emitted units. All fourteen pairs produce identical Clang objects. The relative median and oriented units differ in the unreachable failure destination of a constant remainder operation. The two owning reports identify their selected issuers directly. The predecessor word provider names its library revision, 56673881. The source-equivalent a2a2968bc compiler reproduces all seven predecessor counts in both panels.

Use `--role` and `--case` to isolate an actor or input. The cache retains the emitted C and native programs. `--artifacts` retains each raw Callgrind profile. The receiver reads the physical `Ir` total accumulated inside the marks. An initial source build needs Git history, Lean 4.19.0, Clang 18, Clang++ 18, Rust 1.88 and Linux Valgrind 3.22. [Paired results and diagnoses](../../../results/2026-11-02-history/evidence/stdlib/sort-source-treatments.md)
