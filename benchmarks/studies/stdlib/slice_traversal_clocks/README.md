# Resident slice traversal clocks

These studies time one call to `state_query` on a prepared slice of words or independently allocated two-word owners. Each child constructs its fixture and calls the query once before starting the clock. The clock covers repeated queries and checks the accumulated digest. Destruction, allocation counting and the reference executor have separate observers.

| Study and selection | Checked operation | Historical programs | Original geometries | Accepted groups / attempts | Children, including pilots | Prepared default |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| `stdlib-slice-chunk-position-clocks` | Return windows or chunks and compare each range's two endpoints | Vive, Rust | 96 | 768 / 1,044 | 2,472 | 0.294 s |
| `stdlib-slice-iterator-clocks` | Forward, reverse, alternate, skip, clone or exhaust a resident iterator | Vive, Rust | 64 | 512 / 547 | 1,350 | 0.270 s |
| `stdlib-slice-iterator-clocks -- --owner-order` | Forward, reverse and alternating traversal with a revised owning-element comparator | Previous Vive, revised Vive, Rust, Clang++ | 24 | 192 / 266 | 1,256 | 0.332 s |

The position experiment compares the first and last element **within the returned range**. At width one, those endpoints are the same element. The later `stdlib-slice-resident-values` study compares against a separate resident pivot, including in its width-one case. Its 1,938 historical child observations answer a different question. The iterator study also compares residents against a separate pivot. Its old/new panel changes the order returned at the first unequal word of a borrowed owner. [Resident-value study](../slice_resident_values/) · [Original owner-order study](../../../../core/bench/slice-iter/traversal/owner-order/README.md)

## Run

Use Linux x86-64, Clang 18, Rust 1.88 and Lean/Lake 4.19. Cold preparation reconstructs the checked sources and builds the requested issuers and clients. Repeated commands reuse the products in `.research-cache/slice-traversal-clocks`. Supply `--original-core`, `--candidate-core`, `--before-core` or `--core` to reuse a matching prepared Core tree, or `--issuer-cache` to share source builds across studies.

```sh
./benchmarks/bench study stdlib-slice-chunk-position-clocks
./benchmarks/bench study stdlib-slice-iterator-clocks -- --owner-order
./benchmarks/bench study stdlib-slice-chunk-position-clocks -- --shipping --mode 4 --kind traversal_owner --records 65536 --layout clock-first
./benchmarks/bench study stdlib-slice-iterator-clocks -- --shipping --functional
./benchmarks/bench study stdlib-slice-chunk-position-clocks -- --shipping --singleton-controls --guest --mode 1 --kind traversal_owner --records 65536 --layout clock-first
```

The two ordinary commands use a 4,096-element word window or a forward owning-element scan. They calibrate each program separately to 12 ms and run two opposite orders. `--all-cases` visits the full geometry at this budget. `--full` uses the original fastest-arm shared repeat calibration, 45 ms pilots, 175 ms target and eight balanced groups on the historical pair or quartet. Choose `--cpu N --require-quiet` for an isolated CPU. Every accepted group requires all arms to reach a child CPU/wall ratio of 0.98 and zero busy ticks on the sibling. `--list-cases` lists the original kind, size, mode and link layout. `--report FILE --artifacts DIR` saves the summarized results and individual child/group records.

`--shipping` holds the query and fixture fixed and runs the pre-unification and post-unification Core issuers against Rust and Clang++. The C++ programs use the same resident descriptors and compare their payloads directly. The owner-order selection keeps its original C++ program. `--functional` checks all query modes at lengths 0, 1, 4, 17, 4,096 and 65,536, both linked layouts, independent expected digests, reference execution where the historical source supplied it, and the allocations of a prepared query. `--guest` counts three calls to the marked query under Callgrind. `--singleton-controls` adds two post-unification checked source treatments to the position study. One folds equality for a one-element range. The other folds the complete width-one traversal to the original unsigned digest recurrence.

`--history` independently grades the preserved historical child/group records. The first two tapes and their original source bindings are in `history.json.gz`. The four-role tape comes from the original Git evidence. The grader recomputes every digest, the order and eligibility of each group, all 304 published timing rows and the 12 owner-order decisions. The position-source handoff carried a byte-identical copy of the first 2,472-child tape, which contributes one set of observations here. [Measured source, fresh clocks and causal controls](../../../results/2026-11-02-history/evidence/research/slice-traversal-clocks.md)

## Source roles

| Selection | Measured source | Source used to reconstruct the checked workload and its compiler |
| --- | --- | --- |
| Position ranges | `2276952c`, checked under `aa6021b9` | The published source carrier `37f3d106` includes the workload and original source binding. Its workload publication is `4e3539ab`. The issuer source is carried by `b502f684`. |
| Resident iterator | `93f2f51a` | The original public source and issuer `20254fbc`. |
| Revised owner ordering | `0d5643cf` | The public source carrier `5e458385` and the previous iterator source. |
| Shipping comparison | `b5df8260` and `c6014b6e` | The original checked source with each matching Core runtime, plus the independent native language controls. |

The historical position handoff reproduced all eight scored executables when the original build paths were retained. The fresh measurements build and run the same selected workload from the public source carrier. [Position source bindings](../../../../core/bench/slice-chunks/traversal/results/sources.json) · [Four-role source and outputs](../../../../core/bench/slice-iter/traversal/owner-order/results/)
