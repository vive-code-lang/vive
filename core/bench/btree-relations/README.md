# Borrowed ordered-set queries

`BTreeSet` exposes shared extrema, size, emptiness, subset, superset, and disjointness. The tests generate two independent trees, vary their insertion order, remove entries to shrink roots, and compare their resident keys. They also pass two shared views of one tree to the same query. Rust 1.88 and a separate Python set calculation supply the expected values. The allocation harness denies each allocation in turn and checks the result, retry, and release of both inputs. A separate map client keeps both extremal entries live while reading the original heap-owned values. Two rejected clients drop a binding while its payload is borrowed or return a key borrowed from the wrong set. [Set histories](set_relations.vive) · [Rust oracle](oracle.rs) · [Map owner client](map.vive) · [Functional runner](check.py)

With `--sanitize`, the set and allocation-trace executables use ASan/UBSan. The separate map-owner executable runs at `-O2` without sanitizers and is compared with Reference.

```sh
CC=gcc-13 RUSTC=rustc python3 bench/btree-relations/check.py --sanitize
```

## Measurement

Each timed invocation builds and drops two sets. Even modes perform setup only. The adjacent odd mode builds the same two trees, runs eight relation queries, then drops them. For extrema, the odd mode reads first and last from each tree 128 times. The left tree is built in descending order and the right tree in ascending order. Skewed cases contain one left key per 32 right keys. Each arm consumes the result in the same rolling digest. [Vive workload](set_relations.vive) · [Rust BTreeSet](controls.rs) · [C++ std::set](controls.cpp) · [Independent digest](measure.py)

| Modes | Layout and operation |
|---|---|
| 0, 1 | Equal sets, subset |
| 2, 3 | Interleaved even/odd keys, disjoint |
| 4, 5 | Nonoverlapping intervals, disjoint |
| 6, 7 | Small set contained in the large set, subset |
| 8, 9 | Small set beyond the large set, disjoint |
| 10, 11 | Equal sets, repeated extrema |

Rust 1.88 uses its standard `BTreeSet`. GCC 13 uses `std::set` with ordered iterators and `std::includes` for comparable sizes and `find` for small inputs. Both clients use a compiler barrier at each repeated query. The release builds target x86-64-v3 and every arm uses the same repeat count in a size and mode.

At 65,536 keys, the following times include construction, the queries above, and disposal. Times are median milliseconds per full invocation. Ratios are medians of within-block ratios. The last column compares the selected Vive implementation with the prior scan in a separate experiment.

| Layout | Vive (ms) | Rust (ms) | C++ (ms) | Vive/Rust | Vive/C++ | Vive/prior scan |
|---|---:|---:|---:|---:|---:|---:|
| Equal, subset | 12.823 | 8.470 | 20.570 | 1.512 | 0.623 | 0.988 |
| Interleaved, disjoint | 12.944 | 9.335 | 21.147 | 1.385 | 0.613 | 0.987 |
| Separated, disjoint | 7.192 | 6.390 | 14.889 | 1.128 | 0.486 | 0.732 |
| Skewed, subset | 6.609 | 6.097 | 9.510 | 1.084 | 0.697 | 1.043 |
| Skewed, disjoint | 4.044 | 4.861 | 7.475 | 0.832 | 0.539 | 0.841 |
| Repeated extrema | 7.334 | 6.392 | 14.988 | 1.147 | 0.490 | 1.001 |

The endpoint check avoids allocating readers for separated inputs. Keeping it outside the scan recovered the time an earlier version lost on equal and interleaved sets. The selected version took 4.3% longer on the skewed subset case than the prior scan. [All Vive variants](results/variants.tsv) · [Allocation counts](results/allocations.tsv)

The initial four-arm study ran each of the 24 possible orders per case. Implementation selection then ran the prior scan, the combined endpoint/scan version, and the selected version in 12 blocks per case. Each of the six orders ran twice. The primary comparison of the selected version with Rust and C++ used the same 12-block design at 4,096 and 65,536 keys, with 864 timed processes. An earlier interrupted run was excluded after another build began using the same physical core. [Primary timings and quartiles](results/selected.tsv)

The table uses a separate confirmation on CPU 76. For each of the six active layouts at 65,536, all six implementation orders ran once. A block qualified only if **all three** processes had zero measured busy ticks on sibling CPU 77 and at least 98% process CPU time relative to wall time. Thirty-six of 50 attempts qualified. The smallest CPU-to-wall ratio among accepted processes was 99.87%. [Confirmation timings and quartiles](results/quiet.tsv)

From `core/`, with the Vive compiler built and a CPU reserved locally, the repository driver builds and measures the three implementations. Its `--previous` option adds an already built fourth arm.

```sh
CC=gcc-13 CXX=g++-13 RUSTC=rustc python3 bench/btree-relations/measure.py \
  --out /tmp/vive-ordered-relations --source-revision "$(git rev-parse HEAD)" \
  --cpu "$BENCH_CPU" --target-ms 360
```
