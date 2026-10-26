# Adjacent deduplication

`vector_dedup<T:key>` preserves the first original element of each consecutive equal run. A later equal element separated by another key is retained. The algorithm scans the live vector once through a typed compaction cursor. It holds the first owner of each run in a local, drops later equals as they are encountered, and moves that survivor into the kept prefix when the run ends. It retains the vector's allocation and uses constant extra space. [Checked implementation](../../std/dedup.vive) · [Compaction cursor](../vector-compact/README.md)

The native tests cover all ternary inputs through length seven, longer runs, nonadjacent duplicates, alternating words and mixed runs. Equal-content owners receive independent allocations. The oracle verifies the retained physical addresses in order, every discarded pointer exactly once, and zero extra allocations. Refused construction exercises every allocation boundary. Selected traces also run through the reference interpreter.

```sh
CC=clang python3 bench/vector-dedup/check.py
CC=gcc python3 bench/vector-dedup/check.py --sanitize
```

## Native controls

Each arm constructs a reserved vector, compacts adjacent equal values, folds every survivor in reverse order and destroys the vector. The keys are words or independent two-word owners. Four input patterns cover distinct keys, runs of eight, one equal run, and two alternating keys. Rust uses `Vec::dedup`. C++ uses `std::unique` and `erase`. The untimed audits count all releases and check the number of separately owned payloads. [Vive workloads](dedup_owners.vive) · [Rust](controls.rs) · [C++](controls.cpp)

```sh
CC=clang CXX=clang++ RUSTC=rustc python3 bench/vector-dedup/measure.py \
  --out /tmp/vive-dedup --source-revision "$(git rev-parse HEAD)" --cpu 30
```
