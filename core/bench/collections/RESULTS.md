# Checked word collections versus C++ and Rust

On one Linux x86-64 machine, Vive’s growing vector, deque and map took 1.06×, 1.04× and 1.11× Rust’s time. All three were faster than their C++ standard library counterparts on these workloads. When capacity was known in advance, the largest gap was the map: Vive took 1.28× Rust’s time. These figures describe the operations below, not general language performance.

| Workload | Vive (ms) | C++ (ms) | Rust (ms) | Vive/C++ median [IQR] | Vive/Rust median [IQR] |
| --- | ---: | ---: | ---: | ---: | ---: |
| Growing vector | 0.243 | 0.430 | 0.229 | 0.574 [0.561–0.586] | 1.061 [1.045–1.074] |
| Growing deque | 0.371 | 0.385 | 0.356 | 0.930 [0.910–0.968] | 1.037 [0.995–1.065] |
| Growing map | 3.934 | 8.277 | 3.541 | 0.478 [0.463–0.489] | 1.105 [1.076–1.126] |
| Vector, capacity reserved | 0.248 | 0.225 | 0.231 | 1.089 [1.059–1.146] | 1.075 [1.046–1.116] |
| Map, capacity reserved | 2.176 | 6.710 | 1.668 | 0.321 [0.310–0.333] | 1.281 [1.242–1.334] |

Times are medians per invocation. Ratios are the medians of paired times within each block, so they need not equal the ratio of the displayed medians. Lower is faster. [All 360 timing samples](timings.tsv) · [Runner and Python oracle](run.py) · [C++](containers.cpp) · [Rust](containers.rs)

- [Vector](vector.vive): append 65,536 generated words, read every element in a permuted order with checked indexing, then pop every element from the back.
- [Deque](deque.vive): append 65,536 words, pop half from the front, push another 65,536 at the front and drain from the back. This exercises growth with a wrapped head.
- [Map](map.vive): insert 65,536 distinct keys, look them up in permuted order, overwrite each value, then erase every key and return its former value. All three implementations use the same 64-bit mixer. The C++ control is `std::unordered_map`; the Rust control is `std::collections::HashMap` with the benchmark hasher. The reserved runs change only the constructor. C++ `std::deque` has no reserve operation, so it has no reserved comparison. Stack, queue and set behavior is tested but not timed independently.

The runner warms each binary, pins execution to a single CPU, shuffles workload order, and balances all six language orders across 24 blocks. Each sample times eight complete invocations in one process, including allocation, growth, destruction and output, with process startup excluded. Vive outputs its digest and allocation receipts as JSON; the controls output the digest. An independent Python model checks both input sizes (32 and 65,536). At size 32 the generated program’s entire output, including receipts, also matches the Lean interpreter.

Measured on 2026-10-25 on an Intel Xeon Platinum 8573C, CPU 30. Vive emits C for Clang 18.1.3. C++ used the same Clang version and Ubuntu libstdc++ 14.2.0. Rust used rustc 1.88.0 with LLVM 20.1.5; glibc was 2.39. All three targeted `x86-64-v3` at optimization level 3. Rust used `panic=abort`. Use a CPU in your affinity mask:

```sh
cd core
lake build
lake env lean Audit.lean
CC=clang python3 bench/native/check.py
CC=clang python3 bench/collections/check.py
CC=clang CXX=clang++ python3 bench/collections/run.py --out /tmp/vive-word-collections --cpu 30
```

The [collection tests](check.py) compare operation traces to independent models, including empty and oversize accesses, keys zero and UINT64_MAX, wrapped growth, a full cycle of displaced groups after deletion, allocation refusal and reuse after failure. They compare each native run to the raw machine and require exactly one release receipt per issued epoch. The Lean audit covers the core’s ownership rules and the key mixer’s injectivity; the native backend, allocator and C compiler remain outside the proof.

## Library-declared frames

With vector, deque, map and set storage declared in Vive source, the same runner collected another [360 timing samples](frame-timings.tsv). The named-frame clients call the public disposal procedure and carry the digest in a separate caller slot. Python, Vive, C++ and Rust agreed for all five workloads at 32 and 65,536 elements; the smaller cases also matched the Lean machine, including release receipts.

| Workload | Vive (ms) | C++ (ms) | Rust (ms) | Vive/C++ | Vive/Rust |
| --- | ---: | ---: | ---: | ---: | ---: |
| Growing vector | 0.268 | 0.454 | 0.250 | 0.580 | 1.078 |
| Growing deque | 0.396 | 0.415 | 0.371 | 0.930 | 1.032 |
| Growing map | 3.926 | 8.369 | 3.640 | 0.471 | 1.092 |
| Vector, capacity reserved | 0.260 | 0.247 | 0.248 | 1.051 | 1.050 |
| Map, capacity reserved | 2.243 | 6.780 | 1.769 | 0.317 | 1.231 |

These are medians from 24 paired blocks of eight invocations on the Xeon 8573C, CPU 30, with the compiler versions and build settings above. Vive used the unified runtime with `VIVE_OBSERVE=1` for its checked digest and receipts. This compares the three implementations; it does not isolate the cost of adding frames. All five timed C files were byte-identical to fresh output from the final compiler, including the native export changes. The independent [erasure test](frames.py) also compares emitted C for the same raw-slot and named-frame program. Set operations are covered by model tests but have no separate timing.
