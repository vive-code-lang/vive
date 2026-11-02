# Prepared collection query counters

The deque range and slice-match studies prepare the original word or owning-key fixture once, mark three queries on it, then destroy the fixture after the allocation observer stops. The shared glibc interposer records malloc, calloc, initial realloc, free, resize and 16-byte allocation events. It also reports the bytes requested and retained during the query. A positive control allocates and resizes inside the query while keeping fixture allocation and final release outside it.

    ./benchmarks/bench study stdlib-prepared-allocation-deque-range
    ./benchmarks/bench study stdlib-prepared-allocation-slice-match
    ./benchmarks/bench study stdlib-prepared-allocation-slice-match-three-way --original
    python3 benchmarks/studies/stdlib/prepared_queries/run.py all --before-core ../vive-before/core --out /tmp/query-counters

The default inputs have 32 or 512 elements. `--original` restores 4,096 and 65,536. The three-way slice study also collects Callgrind guest instructions inside one public `state_query` call. It retains the empty-prefix control and the original contains-tail, matching-prefix, last-key-mismatch and ascending-order cases. The Rust and C++ adapters use the archived container implementations. The checked adapter uses the issuer’s resolved workers and the same original fixture. [Deque study](../../../../core/bench/deque-range/README.md) · [Slice study](../../../../core/bench/slice-match/query-only/THREE_WAY.md)

Use `--prepare DIR` in a compiler checkout to export the checked units and runtime headers. On Linux x86-64 with glibc, Clang, rustc and Valgrind, run the same study with `--prepared DIR --out BUILD`. Use `--built BUILD` to repeat an observation without compiling. A run with `--before-core` reports its earlier issuer separately. The two-arm and three-arm slice allocation tables share their Vive and Rust observations when running `all`. The source models check every digest independently of the measured native arms.

| Historical table | Original rows | Measured boundary |
| --- | ---: | --- |
| Deque range allocation | 128 | Three traversals, sixteen modes, word and owning rings, Vive and Rust |
| Slice query allocation | 64 | Three queries, eight modes, word and owning slices, Vive and Rust |
| Three-way slice allocation | 96 | Same query observations with a C++ arm |
| Three-way slice instructions | 30 | One marked call at each of five shapes, two representations, three arms |

## Linux qualification

On the Xeon with glibc 2.39, Clang 18.1.3 and Rust 1.88.0, every prepared query returned the source-model digest and recorded zero allocation events and zero requested or retained bytes. Each size profile has 320 distinct heap observations and 40 marked instruction counts including both checked compilers. The positive allocation control requested 104 bytes with an 80-byte peak.

At the original sizes, the earlier and unified Core compilers produced identical guest counts on all ten shapes. C++ and Rust reproduced all twenty archived counts. Vive reproduced nine of ten. The ascending 65,536-element owning slice used 1,441,798 guest instructions with either compiler, compared with the historical 1,638,403. On the matching word-prefix query the two Vive compilers each used 262,167 instructions, against 35,677 for C++ and 34,874 for Rust. [Bounded observations](../../../results/2026-11-02-history/evidence/stdlib/prepared-queries-bounded.json.gz) · [Original-size observations](../../../results/2026-11-02-history/evidence/stdlib/prepared-queries-original.json.gz)
