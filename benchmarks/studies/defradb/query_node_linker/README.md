# Compare policies inside a DefraDB query node

The `defradb-query-node-shipping` study holds the Rust DefraDB application at `76e33a06` and changes the policy called by its query node. The `rust` arm uses handwritten Rust. The other four arms use policies emitted as Rust or C by two frozen Core compilers, `before` (`b5df8260`) and `after` (`c6014b6e`). Each compiler uses its corresponding port adapters. These names refer to fixed revisions on every run. [Source pins and build](frozen.py) · [Related application studies](../README.md)

## Check the returned rows and time the node

For a fresh Linux build, use a checkout of [Rust DefraDB at the pinned revision](https://github.com/sourcenetwork/defradb.rs/tree/76e33a06a85d4e5108a59f2aac92070df70e51de), Vive Git history containing both compilers and the `6ca5741a` node fixture, Lean 4.19, Clang 18, LLVM ar 18 and Rust 1.99.1. Populate the locked Cargo dependencies in the offline cache. From the Vive repository root, replace the upstream path below. The first command builds the products and validates each policy. The second reuses those products for timing.

```sh
work=$(mktemp -d)
./benchmarks/bench study defradb-query-node-shipping -- \
  --defradb /path/to/defradb.rs --cache "$work/products" \
  --events check --artifacts "$work/check"
./benchmarks/bench study defradb-query-node-shipping -- \
  --cache "$work/products" --artifacts "$work/clock"
```

The default covers `offset_page` and `exhausted_offset`, each with fresh and initialized nodes, in two blocks. The fresh clock includes node initialization. The initialized clock prepares a batch of nodes first. Both clocks cover consuming and dropping each node and accumulating the result digest. [Timed loop](https://github.com/vive-code-lang/vive/blob/6ca5741a530398ca8a9eb0b1668fdb07a8c63f29/ports/defradb/bench/query_policy/node.rs)

Pass `--case offset_page` to narrow the input or `--all-cases` to cover all twelve queries. `--blocks` and `--seed` control the sampling schedule. `--cpu` selects a Linux CPU. To use existing compiler builds, pass `--before` and `--after` with the matching Core directories.

The driver checks rows, poll and next-call counts, page metadata, errors and the digest against the independent fixture. It records allocations in a separate audit process. Read `$work/clock/result.json` by query and phase. The `absolute` entries give wall or CPU nanoseconds per query, and `paired` gives ratios and differences within matched blocks. `plan.json`, `children.jsonl` and `validation.jsonl.gz` retain the schedule, child observations and oracle checks. [Runner](run.py) · [Comparison logic](grade.py)

## Recheck the earlier linker experiment

The original experiment varied Cargo linkage around a single Vive policy revision, `6ca5741a`. Its five treatments and companion symbol builds answer a different question from varying the compiler. To recheck the saved observations against the original query oracle, use the direct driver from the repository root. This requires the fixture revision in Vive Git history.

```sh
python3 benchmarks/run_study.py benchmarks/studies/defradb/query_node_linker/run.py \
  --events regrade --artifacts /tmp/vive-query-regrade
```

The expected summary has 720 groups, 3,600 children and 360 validation records. With prepared products, the direct driver also supports `--events symbols` for linked call sites and `--original` for the twelve-case launch schedule. [Archived observations](original.json.gz) · [Application timings and linked call sites](../../../results/2026-11-02-history/defradb-query-node-linker.md)
