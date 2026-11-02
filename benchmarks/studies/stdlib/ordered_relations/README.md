# Borrowed BTreeSet relations

Build two independent ordered word sets, run subset, disjointness or extrema queries, then destroy both. The historical three-way study compares a scan, an endpoint check inside the scan, and an endpoint check in a separate procedure. The resident-query study times the same borrowed queries after both sets have been built. [Results](RESULTS.md) · [Original workload and independent digests](https://github.com/vive-code-lang/vive/tree/2b88ac181fe94e8aa5c57c982d75a99115137b30/core/bench/btree-relations)

```sh
./benchmarks/bench study stdlib-btree-relation-variants
./benchmarks/bench study stdlib-btree-relation-unification --size 65536 --mode 7
./benchmarks/bench study stdlib-btree-relation-resident-queries --size 65536 --mode 1
```

The prepared defaults took 0.09–0.35 seconds on a Xeon Platinum 8573C. On a fresh Linux x86-64 checkout, use Lean 4.19.0, GCC and G++ 13, Clang and Clang++ 18, and Rust 1.88. The marked instruction mode also uses Valgrind and its headers. The launcher stages public Git sources and builds the required issuers on first use. You can reuse built Core directories with `--original-core`, `--before-core` and `--after-core`. Use `--cache` to retain products and `--work` to choose where the JSON report and individual attempts are written.

| Study suffix after `stdlib-btree-relation-` | Programs and observation |
| --- | --- |
| `variants` | Original GCC-built prior scan, combined endpoints and selected split endpoints. |
| `initial-controls` | The original prior and combined implementations, Rust BTreeSet and GNU C++ std::set. |
| `original-controls` | Selected implementation, Rust and GNU C++. |
| `unification` | All three historical library treatments under each frozen Core issuer, plus Rust and Clang C++. |
| `skew-probe` | Original and shipping library controls that go directly to the existing per-key lookup path for a small subset, plus both frozen issuers, Rust and Clang C++. |
| `resident-queries` | Both frozen issuers with the shipping library, Rust and Clang C++. Each program brackets its original query loop with the same pair of observer calls. |

`--full` runs all 24 size/mode combinations. The historical workloads use 4,096 or 65,536 right-hand keys. The skewed cases use one left-hand key for every 32 right-hand keys. All sources build the left tree in descending order and the right tree in ascending order. An even mode builds and drops the sets. Its adjacent odd mode also runs eight queries, or 128 pairs of first/last reads from both sets in mode 11. The clock covers the entire lifecycle in the first five studies. In the resident study, the digest calculation inside the original query loop is included and both trees remain live throughout the interval. Even resident modes measure the empty interval.

| Modes | Input and query |
| --- | --- |
| 0, 1 | Equal sets, subset |
| 2, 3 | Interleaved even and odd sets, disjointness |
| 4, 5 | Separated key intervals, disjointness |
| 6, 7 | Small contained set, subset |
| 8, 9 | Small separated set, disjointness |
| 10, 11 | Equal sets, repeated extrema |

`--check-only` verifies the full digest once per program and shape. `--instructions` uses Callgrind for a single checked history. For `resident-queries` the client opens and closes instruction collection inside the query loop boundary. `--stage-only` restores the source roles without compiling, and `--history` reads the saved original observations without an SDK. Use `--recorded` on one of the first three studies to repeat its complete original command order and calibrated repetition counts. The selected original comparison also accepts `--confirmation --cpu N --sibling M` on a reserved physical Linux core. It repeats the 36 originally admitted three-program blocks and requires zero busy ticks on the sibling and at least 98% child CPU time relative to wall time.

The common workload and independent language controls come from public revision `2b88ac181`. The two readable patches reconstruct the earlier checked library treatments from that source. Public Core `7ec365233` reproduces the three original Vive products. The held comparison uses public Core `b5df8260c` and `c6014b6e7`. The shipping study uses the library from `b5df8260c` under both issuers. The post-unification input drops the retired `import storage` line. The resident source adapter adds two scoped foreign observer calls to the original checked client and places them at the same locations in the Rust and C++ controls. [Recovered schedules](original.json.gz) · [Fresh observations](qualification.json.gz)
