# Adjacent deduplication

Use `dedup(edit vec)?` from `std.vector` to keep the first resident
of each run of equal keys. Equal residents separated by a different
key both survive. The scan compares adjacent residents in place.
The first match opens compaction at the earlier resident and releases
the later one without a second comparison. The vector retains its
allocation and capacity. A unique vector stays in place.

The [record client](samples.vive) compares both a lane and an owning
payload. Equal owners can have different addresses. Twelve samples
produce eight runs. Ignoring the lane would leave six.

The [typed trace](trace.vive) builds a vector from input bytes and calls
the exported worker, `vector_dedup(edit vec)?`. The [workload](workload.vive) defines
one `Runs` family for the word and owner clients. The owner client
allocates a fresh payload for each input and reads both words of every
survivor before releasing it.

The native tests cover all ternary inputs through length seven, longer runs, nonadjacent duplicates, alternating words and mixed runs. Equal-content owners receive independent allocations. The oracle checks the survivor addresses, release of each duplicate in input order, and zero extra allocations. Refused construction exercises every allocation boundary. Selected traces also run through the reference interpreter.

```sh
CC=clang python3 bench/vector-dedup/check.py
CC=gcc python3 bench/vector-dedup/check.py --sanitize
```

## Execution in Core

The [installed reader](../../../proofs/lean/ViveProofs/Libraries/Authored/Deduplication.lean)
links the worker and its equality procedure to the caller’s selected
resident type. For `n < 2^64` residents in the structural plan’s
domain, `Structural.executes` proves that the Reference machine
returns the same capacity, survivor list and memory as the
[run model](../../Vive/Core/Reference/Library/VectorDedup/Natural/Runs.lean).
The model accounts for every resident and releases later duplicates
in input order. For any key projection that agrees with comparison,
the projected survivors match `List.eraseReps` on the input keys.

The [worker proof](../../Vive/Core/Reference/Library/VectorDedup/Natural/Execution.lean)
charges at most `12*n + 7` instructions plus the cost of comparing
each resident after the first. For words, `16*n + 7` suffices.
For owner keys, `19*(n + w) + 7` suffices, where `w` counts all
payload words. The [model of owner release](../../Vive/Core/Reference/Library/VectorDedup/Owners/Model.lean)
also proves the exact allocation IDs appended to the release history.
The [executable checks](../../../proofs/lean/checks/Authored.lean) read
the selected instructions. Native addresses and timings come from the
separate execution controls.

## Native controls

Each arm constructs a reserved vector, compacts adjacent equal values, folds every survivor in reverse order and destroys the vector. The keys are words or independent two-word owners. Four input patterns cover distinct keys, runs of eight, one equal run, and two alternating keys. Rust uses `Vec::dedup`. C++ uses `std::unique` and `erase`. The untimed audits count all releases and check the number of separately owned payloads. [Vive workloads](dedup_owners.vive) · [Rust](controls.rs) · [C++](controls.cpp)

```sh
CC=clang CXX=clang++ RUSTC=rustc python3 bench/vector-dedup/measure.py \
  --out /tmp/vive-dedup --source-revision "$(git rev-parse HEAD)" --cpu 30
```

## First-duplicate scan

The Rust 1.88 comparison covers 3,484 histories, including a first duplicate at either end or in the middle of a 32-element vector. Across words and separately allocated owners, the alternating scan matched 6,968 native histories and 23,746 original owner releases. The Reference interpreter matched 210 selected cases.

The elapsed comparison used the Core compiler at `cea48e72`, structural scan `4ff928a6`, and the fresh-vector driver at `e5209674`. Each operation received a freshly constructed vector. The clock excluded construction and destruction of the returned vector. Clang++ 18 used libstdc++ `std::unique` followed by `erase`. Two link layouts each contributed eight admitted pairs per case. Across 24 cases, 192 of 765 pairs passed the CPU controls.

For 65,536 distinct items, the new scan took 0.501–0.502 times the previous Vive elapsed time for words and 0.764–0.771 times for owners. With runs of eight words the ratios were 0.556 and 1.076. For owning values the largest repeated-key regression was 2.5%. The instruction table uses mode 0 for distinct keys, 1 for runs of eight, 2 for all equal, and 3 for alternating keys. [Paired timings](results/borrow-scan/elapsed.tsv) · [Instructions](results/borrow-scan/instructions.tsv)

To rebuild a measured subject, use `fresh.py` from the checkout containing the driver. `LIBRARY` is the core directory at `ecc84913` for the original Vive scan or `4ff928a6` for the alternating scan. `ISSUER` is the core directory built at `cea48e72`. With Lean 4.19 on PATH, run the following from `core`. The two executables differ only in object link order. Change `words` to `owners` for the independently allocated payload case, or `--arm vive` to `--arm clang` to rebuild the C++ comparison. Use a fresh output directory for each combination.

```sh
export LEAN_PATH="$ISSUER/.lake/build/lib/lean"
python3 bench/vector-dedup/fresh.py "$LIBRARY" "$ISSUER" /tmp/dedup-fresh-words --kind words --arm vive
/tmp/dedup-fresh-words/clock-first 65536 0 1
/tmp/dedup-fresh-words/kernel-first 65536 0 1
```

The executable prints the sum of the per-repeat digests and the elapsed nanoseconds inside the deduplication calls. Each repeat constructs a fresh original vector. The generated `timed.c` or `timed.cpp` retains the exact boundary calls around the outlined operation.
