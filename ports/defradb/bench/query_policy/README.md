# Limit and backward-cursor comparison

This is the protocol for a pending measurement, not a performance result. It compares actual DefraDB query-node lifecycles and, separately, public stored-document requests. Node-only measurements do not establish a database speedup.

## Source controls

Use Rust DefraDB `76e33a06a85d4e5108a59f2aac92070df70e51de` and Vive `c2be66d2fd9df4b24655e6d41ffdbdf43d6b28b3`. Build three arms in separate, initially empty Cargo target directories:

1. The original Rust limit and cursor implementations.
2. The integrated limit/cursor loops with generated scalar Rust policies.
3. The same integrated loops with the borrowed native limit and backward-next policies.

Apply only the limit/cursor changes needed for these arms. Keep all other source, dependency locks, features, Rust release settings and native compiler flags matched. `port.py` default and `--native-core` are not arm definitions: both introduce unrelated substitutions, and the latter also installs native DB code. Keep the scalar backward-row, backward-finish and forward policies identical in arms 2 and 3.

Use the existing production bindings and build rules. Record the exact generated sources, compile/link commands and native archive selected by each executable. Verify native entry execution in a separate diagnostic run. A copied populated Cargo target is not an acceptable substitute for a clean arm, even when the native archive watch has been fixed.

The prepared Linux toolchains are Rust/Cargo 1.99.1, Lean 4.19.0 and Clang 18.1.3. Preserve the pinned Rust release profile and the native adapter's production `-O2 -fPIC -pthread` flags. Any alternative optimization flags require a separate comparison.

## Node workload

Compile one common harness against each arm's actual `query::LimitNode` and `query::plan::CursorNode`. Use their public `PlanNode` lifecycle and asynchronous dispatch. A fixture source supplies documents; it does not reimplement either tested node. Seed documents have a unique string ID, numeric rank and a fixed 64-byte payload. Fixture creation is outside measurement and identical between arms; node/source construction, document cloning, buffering, result consumption and destruction are included wherever the stated boundary requires them.

| Case | Child rows | Limit | Offset or boundary |
| --- | ---: | ---: | --- |
| Empty limit | 0 | none | offset 0 |
| Immediate stop | 4,096 | 0 | offset 0 |
| Single row | 1 | 1 | offset 0 |
| Offset page | 4,096 | 64 | offset 2,048 |
| Exhausted offset | 4,096 | 64 | offset 4,097 |
| Full stream | 65,536 | none | offset 0 |
| Empty indexed backward | 0 | 64 | before rank 0 in a one-row fixture |
| Single indexed backward | 1 | 1 | before rank 1 in a two-row fixture |
| Indexed backward page | 4,096 | 64 | before rank 4,096 in a 4,097-row fixture |
| Slow-buffer backward page | 4,096 | 64 | no boundary |
| Slow-buffer backward boundary | 4,096 | 64 | before the document at rank 2,048 |
| Long slow-buffer backward | 65,536 | 64 | no boundary |

For indexed backward cases, child rows count the eligible rows before the boundary, not the full database fixture. Supply those rows in descending eligible order; the node reverses the collected page. Use a valid token with schema-typed order keys and a source accepting the matching seek. An index's presence alone does not make the public backward query take this branch: the pinned builder chooses slow buffering without a before token. Keep no-token queries against indexed collections as slow-path controls. A slow-path child may still read an index. The public tier must verify an accepted seek, not just a nonzero index-read count. Slow before-boundary matching uses the actual document ID; a rank above identifies the fixture document, not a numeric comparison performed by the cursor.

Run each case at two distinct boundaries:

- **Fresh lifecycle:** construct the source and node, initialize, start, consume through EOF, read page information, close and drop.
- **Initialized consumption:** construct, initialize and start outside the measured interval; measure consumption from the first `next()` through EOF, page information, close and drop. This includes the backward cursor's first-call fill and destruction of retained documents. It is not a prefilled-buffer timing.

Consume ordered row values and all four page-information fields identically in every arm. Retain independent expected outputs. `exec_info.iterations` counts public calls, so validate child polling separately. Run the existing limit differential and cursor-node suites for errors, cancellation, retained state, zero limits, overflow and both backward algorithms. Keep their Arc/Mutex/trace observers outside performance runs.

## Public database workload

Use the same three source arms to run public stored-document queries over the same schema and data, including limited/offset reads and accepted-seek and slow-buffer backward pages. Include empty, one-row and 4,096-row collections. For matched ranked pages, compare a valid keyed before token with a valid legacy document-ID-only token over the same boundary and indexed fixture. The latter selects slow buffering. Decode and compare rows, cursor tokens and page flags; preserve the intended distinction that public GraphQL `limit: 0` is unlimited while a directly constructed `LimitNode(Some(0))` stops immediately; the ordinary cases below avoid a pinned index-pushdown defect.

Use GraphQL over localhost HTTP with the Regolith storage backend. Measure complete requests from submission through reading and decoding the response. For every arm/case/block, start an owned fresh server process over a private copy of the same prebuilt database fixture. No target query runs before its first measured invocation; readiness checks only establish that the socket is listening. Generate before tokens and run explain on a separate validation copy, not on the measured server. Data loading and index construction are outside the query interval. This is the first target request on a fresh server, not a machine-cold measurement: OS/file caches are not flushed, and their reuse is recorded.

Server children explicitly receive `RUST_LOG=error` to match `--log-level error`, because the CLI gives `RUST_LOG` precedence. Server receipts and the measurement protocol record this environment override. This applies to future harness runs; previously recorded cohorts retain their original environment and logs.

After that first measurement, run exactly three untimed copies of the same request, then time a batch of 64 further requests on the same server with the same client connection-reuse policy. Keep those repeated requests separate from the first sample. The inspected ordinary read path constructs a new plan for each request; repeated requests reuse the server and warm storage/metadata, not a drained cursor node. Record any other cache behavior from the pinned path. Confirm the intended scan/index plan in a separate diagnostic process. Report server process CPU and client wall time separately. Do not infer a first-call improvement from warmed queries or node-only results.

## Collection and reporting

Freeze the source and workload matrix before timing. Use 24 balanced blocks: each of the six arm orders appears four times per cell. Fix node repetitions from an excluded pilot before collecting results; use the same count in all arms. Record raw wall and process-CPU times, repetitions, attempted/completed operations, and every failure or timeout. Normalize only by completed operations. Each fresh repetition constructs and drops its own node; each initialized repetition has its own setup outside the interval. Collect allocation calls, bytes and releases in separate runs of identical work; allocator observers and native-entry counters are absent from timing builds.

Report scalar/original, native/scalar and native/original comparisons by case and boundary, retaining all samples and reversals. Keep node, public-request, first-invocation and repeated-invocation results separate. No subset of favorable cells closes the broader first-call/end-to-end Rust-performance objective.

This adds no language, custody or ABI behavior. It exercises the existing interfaces; the paired specifications and compatibility contracts need no semantic change for this benchmark protocol.

## Harness and execution stages

The harness uses the pinned sources above. `prepare.py` creates only the three query-policy variants, records every export/build command and reports their source differences. Pass the two Git archives, the matching `nativeC`/`nativeRust` executables and an explicit Clang path. Its work directory must have empty arm targets and no existing arm source trees.

`run.py build` compiles release executables for ordinary measurement, trace validation and allocation observation, then the full CLI. Trace and allocation observers are separate builds. Saved executables are copied out of Cargo's target directory before another mode can replace them. A completed build command can be resumed with `--resume` when the frozen inputs and command are unchanged; prior output is retained.

Run `check.py --binary TRACE_BINARY --out NEW_DIRECTORY` for each arm before measuring. It checks all twelve cases at both lifecycle boundaries against literal row, payload, cursor, page-flag and polling expectations. It retains all 24 subprocess results, including failures. The indexed fixture owns its actual boundary row and accepts a matching exclusive seek; its rank-byte seek encoding is a fixture interface, not the production storage encoding.

For node measurements, `run.py pilot` selects a common repetition count per case and boundary from an excluded original-arm pilot. `run.py measure` records a seeded plan with all six arm orders four times per cell, then executes that plan. Each binary caps live initialized batches at 1,024 nodes; setup remains outside each initialized interval, while consumption, page-info access, close and destruction remain inside. `run.py audit` observes Rust global allocation calls separately; these counters do not establish live allocation balance or count arbitrary C allocations.

`public.py` has separate `prepare`, `validate` and `measure` stages. It creates the shared Regolith fixture, validates actual rows and minted cursor tokens on private copies, then measures fresh server copies. Before measurement, `seek.py` builds isolated diagnostic copies and supplies the 18 actual constructor observations required by the public runner. Diagnostic builds must wait until the ordinary builds finish because they reuse Cargo targets. Their only source changes are a query feature and a feature-gated constructor trace; saved timing sources and executables remain untouched.

The six ordinary public limit-family cases order by the unindexed, zero-padded `payload`, so they include full scanning and an `OrderByNode`. This preserves the intended rank-ordered rows while avoiding two observed pinned-baseline defects: indexed `limit:0` returns one row, and indexed offset pagination applies the offset twice. Those original queries remain separate untimed diagnostic controls; all six cursor queries still order by indexed `rank`. This tier does not claim indexed-limit performance.

Use the scripts' `--help` output for paths and options. Choose and record CPU masks before collecting timings. Public measurement records requested/effective server and client masks, its seeded 24-block plan, process identity, connection endpoints, first and repeated intervals, and every failed attempt. A passing trace run or node timing does not complete the separate public tier.

## Five-arm stored-query entrypoint

`public_link.py` reuses the stored fixture, twelve public cases and request timing above for the separate C/Rust linking comparison. Its explicit manifest contains absolute paths:

```json
{
  "fixture_creator": "/path/to/pinned/defra",
  "binaries": {
    "scalar": "/path/to/scalar/defra",
    "ordinary": "/path/to/ordinary/defra",
    "plugin-scalar": "/path/to/plugin-scalar/defra",
    "plugin-native": "/path/to/plugin-native/defra",
    "plugin-bitcode": "/path/to/plugin-bitcode/defra"
  },
  "build_provenance": "/path/to/build-receipts.json"
}
```

Run `prepare`, `validate`, then `plan` with the same work directory and `--manifest`. Planning writes three balanced ten-order cycles: 30 blocks per case, 360 groups and 1,800 planned servers. `measure` consumes that stored plan and additionally requires `--server-cpus`, `--client-cpu` and `--seek-proof`. The proof must contain all 30 arm/cursor-case observations tied to these timing paths; use diagnostic builds that preserve each arm's actual compiler/link flags. The original three-arm `seek.py build` settings are not the five-arm build recipe.

After validation, run `public_link.py seek WORK --manifest MANIFEST --diagnostics DIAGNOSTICS`. The diagnostic directory supplies `prepared.json` with `arms[ARM].timing_binary` and `diagnostic-binaries.json` with `arms[ARM].path` for all five arms. The collector checks the six cursor queries per arm on fresh fixture copies, records actual rows and constructor fields, and writes `DIAGNOSTICS/seek-proof.json`. It consumes saved executables and does not build them.

Each server still runs one first request, three untimed warmups and 64 repeated requests. Completion is recorded only after every server returns successfully, and references the executed plan in `measured/`. Server and phase receipts retain adjacent UTC and monotonic/performance-counter observations without assuming synchronized clocks. This entrypoint adds benchmark tooling, not a stored-query performance result or a language/ABI change.
