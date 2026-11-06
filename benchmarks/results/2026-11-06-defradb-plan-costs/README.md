# DefraDB ordering and planner costs

Two fields occupy 12 words in the packed ordering frame. The previous private workspace passed the dynamic 96-byte copy to libc, then loaded the same words to make the decision. The public query planner had a separate cost. Each scan deep-copied its collection version, including every unrelated index, and successive plan nodes copied the field-name map.

## Copied decisions

Median runtime in ns per complete decision, with warm private storage. The 32 blocks alternate the previous Vive build, the new build, the retained Go binary and the maintained Go control in seeded order. Each sample issues 300,000 decisions across forward, reverse, first-mismatch and last-mismatch inputs. The Go columns use native Go callers. Vive keeps the original C status and output-pointer ABI, logical allocation admission and full physical snapshot.

| CPU | Fields | Previous Vive | Vive | Retained Go | Maintained Go |
|---|---:|---:|---:|---:|---:|
| M5 Max | 2 | 6.57 | 4.38 | 6.13 | 5.92 |
| M5 Max | 3 | 7.04 | 6.89 | 6.94 | 6.79 |
| M5 Max | 16 | 17.58 | 17.44 | 24.77 | 24.86 |
| M5 Max | 64 | 69.48 | 64.43 | 90.85 | 89.82 |
| Xeon 8573C | 2 | 10.29 | 5.72 | 8.46 | 8.55 |
| Xeon 8573C | 3 | 10.80 | 10.45 | 10.70 | 11.12 |
| Xeon 8573C | 16 | 20.93 | 20.43 | 30.84 | 30.20 |
| Xeon 8573C | 64 | 67.14 | 64.60 | 110.37 | 110.93 |

A diagnostic kept the full copy, then read the original input during the decision. That changed the two-field time from 10.13 to 6.91 ns on Xeon and from 6.29 to 6.38 ns on M5. This implicates the dependence on recently written storage on Xeon. Both original wrappers called dynamic memcpy. The shipped implementation still reads the private copy. It extends the existing small-copy algorithm to the natural element size. Up to 16 words take at most two fixed-size transfers, and Clang picks the instructions. Larger inputs still use libc. Workspace growth is outside the hot copy path.

The guard-page test exercises both ends of the source and destination. Separate held-out clocks vary alignment and cover small spans, the inline boundary and payloads up to 64 KiB. A bulk-only probe just over the boundary (17 words) costs about 0.3 ns extra on both machines. The complete three-field decision, which uses that size, improves slightly on both. The original byte-copy path has identical instructions on the two targets.

## Complete query plans

Median runtime in µs per measured iteration across 16 counterbalanced blocks of 1,000 iterations. All arms run the public Rust planner and verify which index it selects. Cold includes cloning the input schema, constructing the planner and one plan. Pair includes that setup and two plans. Warm uses a planner that has already handled two untimed requests. Index positions below are one-based.

| CPU | Fields / indexes | Matching index | State | Before field-ID cache | Previous Vive port | New Vive port |
|---|---|---:|---|---:|---:|---:|
| M5 Max | 2 / 1 | 1 | cold | 2.35 | 2.37 | 1.54 |
| M5 Max | 2 / 1 | 1 | warm | 1.57 | 1.57 | 0.79 |
| M5 Max | 16 / 32 | 32 | cold | 36.80 | 36.75 | 18.86 |
| M5 Max | 16 / 32 | 32 | pair | 58.76 | 61.52 | 27.23 |
| M5 Max | 16 / 32 | 32 | warm | 21.21 | 19.59 | 3.30 |
| M5 Max | 8 / 0 | table scan | warm | 4.50 | 4.46 | 2.35 |
| Xeon 8573C | 2 / 1 | 1 | cold | 2.04 | 2.06 | 1.38 |
| Xeon 8573C | 2 / 1 | 1 | warm | 1.28 | 1.25 | 0.68 |
| Xeon 8573C | 16 / 32 | 32 | cold | 47.29 | 47.57 | 26.68 |
| Xeon 8573C | 16 / 32 | 32 | pair | 83.37 | 93.35 | 40.53 |
| Xeon 8573C | 16 / 32 | 32 | warm | 30.92 | 29.87 | 3.72 |
| Xeon 8573C | 8 / 0 | table scan | warm | 5.53 | 5.41 | 1.86 |

The root and child scan nodes now retain the registered immutable schema. The field-name map is shared until a projection changes it, so aliases and child projections retain value semantics. For a single candidate the planner compares borrowed names directly. For competing candidates the field-ID index belongs to the registered version and is prepared on reuse. This removes the separate lock and registry allocation from the first lookup.

An independent run enabled the changes in stages. Timing and allocation counts came from separate executables. Allocation counts agreed on both machines.

| Change enabled | Cold two-field allocations | Warm 32-index allocations | Warm 32-index M5, µs | Warm 32-index Xeon, µs |
|---|---:|---:|---:|---:|
| Previous port | 70 | 780 | 20.67 | 25.32 |
| Share schemas with scans | 57 | 167 | 5.42 | 6.03 |
| Also share and transfer field mappings | 41 | 81 | 3.35 | 3.33 |
| Also bind ordering data to its registered schema | 40 | 81 | 3.45 | 3.40 |

Sharing the schema removes 613 allocations from that warm plan. Sharing the mapping removes the next 86. Moving ordering preparation onto the registered schema saves one allocation on the smallest cold plan. The pair clock includes the cost of binding on the second request. The raw matrix includes intermediate candidate positions, a table scan and the three- and 24-field held-outs.

## Qualification and replay

The pinned Rust query library and integration targets passed 818 tests on each CPU. The upstream storage-failure Lean CI test is ignored by its normal Rust runner. Core host integration passed on M5, and the checked state/refusal and guard-page fixtures also passed as Linux binaries on Xeon. These measurements cover decision and query-plan construction time. Database reads, query execution and compilation are outside the clocks.

Run the [workspace and public planner studies](../../studies/defradb/README.md) at the [tested source revision](https://github.com/vive-code-lang/vive/commit/7aae39e9e16bd8c5023b069d0da9e64899ab4d3c) against the [previous implementation](https://github.com/vive-code-lang/vive/commit/213842632771cd802401eee81a26cc2814093b38). Use `python3 scripts/artifacts.py restore defradb-ordering-plan-costs` for the individual observations and replay clocks. Both planner builds use [DefraDB Rust at the same pin](https://github.com/sourcenetwork/defradb.rs/commit/76e33a06a85d4e5108a59f2aac92070df70e51de).

For the provider controls, start from the previous installed port. Restoring the pinned upstream `planner/builder/{mod,index_methods}.rs` reproduces the pre-cache baseline. Applying `ports/defradb/query_planner/scan_metadata.patch` to the previous port gives the shared-metadata arm. Exclude `document/mapping.rs` and `planner/builder/scan_setup.rs` from that patch for the schema-only arm. Use the same clock source from the new revision for every build.
