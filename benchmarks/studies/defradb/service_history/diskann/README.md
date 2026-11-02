# DiskANN search and PQ kernels

The search studies run the upstream Rust database on three persisted 1,224-node stores. They restore the trained index and eight fitted 256-centroid codebooks, warm the real search, then measure it in resident-cache and stored-code modes. Each run checks the ordered top ten IDs and all distance bits for twenty recorded queries. The table and distance component studies use those same points, books and codes with independent Clang++ and Rust implementations.

From the repository root, prepare the search products and component clients once. The source reconstruction uses the public pinned Rust repository and the checked patches in this directory. Both Core paths must contain their corresponding built `nativeC` and runtime.

```sh
study=benchmarks/studies/defradb/service_history/diskann
cache=.research-cache/benchmarks/defradb-services/diskann
python3 "$study/prepare.py" --cache "$cache" --before-core "$BEFORE_CORE" --after-core "$AFTER_CORE"
python3 "$study/prepare_kernels.py" --cache "$cache" --before-core "$BEFORE_CORE" --after-core "$AFTER_CORE"
./benchmarks/bench study defradb-diskann-table-search
./benchmarks/bench study defradb-diskann-distance-search
./benchmarks/bench study defradb-pq-table-preparation
./benchmarks/bench study defradb-pq-indexed-distances
```

Use `--rust-repo` or `--rust-archive` to supply an existing pinned Rust source. Pass `--cargo-home` and `--offline` to use a populated Cargo cache. The manual wide controls require x86-64 AVX2. `--arm`, `--dimension`, `--mode` on the search client, and `--check-only` isolate a failing case. On prepared products, the default runs keep the original data and reduce repeated measurements. `--original --seed 902941` restores the historical sample count. Add `--extremes --check-only` to a component study to inspect special floating-point inputs.

| Study | Unit | Original schedule per arm and input |
| --- | --- | --- |
| Table search | Complete top-ten search | 31 paired blocks, 180 queries per child, 16/32/64 dimensions, both modes |
| Indexed-distance search | Complete top-ten search | 25 paired blocks, 180 queries per child, 16 dimensions, both modes |
| Table preparation | Allocated 2,048-entry PQ table | 29 paired blocks, 1,500 tables per child, three dimensions |
| Indexed distances | Eight-code distance from the trained table | 31 paired blocks, 856,800 scored codes per child, 16 dimensions |

On the Xeon Platinum 8573C, the unified compiler's complete searches took 0.996–1.004× the earlier table integration and 0.998–1.001× the earlier indexed-distance integration across two seeds. Instrumenting twenty cache queries confirmed 160 calls into the checked table export and 6,959 into the checked distance export. Both returned the same ranked outputs as Rust stock under that instrumentation. The native check also graded six original search executables against all 1,200 ranked hits each. [Qualification and paired ratios](qualification.json)

The component clocks distinguish two costs. At 64 dimensions, unified Vive table preparation took 1.62–1.64× the upstream Rust builder and 1.13–1.48× the scalar Clang++ builder. The retained four-row manual Clang++ control took substantially less time at both 32 and 64 dimensions. At 16 dimensions its two-wide adapter selects a different checked fallback, so that result cannot be attributed to the four-row AVX2 loop. For a complete eight-code distance, unified Vive took 1.62–1.63× the Clang++ row control and 1.64–1.65× its Rust counterpart. Those controls admit a complete 256-entry row once and retain a separate partial-table path. The corresponding whole-search ratios are recorded separately. [Wide table issue](https://github.com/vive-code-lang/vive/issues/185) · [Indexed distance issue](https://github.com/vive-code-lang/vive/issues/186) · [Matched component sources](source/kernels/) · [Fresh and original clocks](../../../../results/2026-11-02-history/evidence/defradb/diskann/)

Finite table prefixes, all original indexed scores, and their partial inputs remain part of normal qualification. In a separate exceptional-input probe, each frozen table library declined 1,200 out of 1,350 generated tables containing special floating-point words. The hand controls accepted them. The distance probe ran 5,120 comparisons and found 72 differences limited to NaN payloads. The public runner reports these results separately from its original finite clock. [Source and expected outcomes](kernel_history.json)
