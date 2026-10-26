# Limit and backward-cursor comparison

This is the protocol for a pending measurement, not a performance result. It compares actual DefraDB query-node lifecycles and, separately, public stored-document requests. Node-only measurements do not establish a database speedup.

## Source controls

Use Rust DefraDB `76e33a06a85d4e5108a59f2aac92070df70e51de` and a single recorded Vive revision. Build three arms in separate, initially empty Cargo target directories:

1. The original Rust limit and cursor implementations.
2. The integrated limit/cursor loops with generated scalar Rust policies.
3. The same integrated loops with the borrowed native limit and backward-next policies.

Apply only the limit/cursor changes needed for these arms. Keep all other source, dependency locks, features, Rust release settings and native compiler flags matched. `port.py` default and `--native-core` are not arm definitions: both introduce unrelated substitutions, and the latter also installs native DB code. Keep the scalar backward-row, backward-finish and forward policies identical in arms 2 and 3.

Use the existing production bindings and build rules. Record the exact generated sources, compile/link commands and native archive selected by each executable. Verify native entry execution in a separate diagnostic run. A copied populated Cargo target is not an acceptable substitute for a clean arm, even when the native archive watch has been fixed.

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
| Scanned backward page | 4,096 | 64 | no boundary |
| Scanned backward boundary | 4,096 | 64 | before rank 2,048 |
| Long scanned backward | 65,536 | 64 | no boundary |

For indexed backward cases, child rows count the eligible rows before the boundary, not the full database fixture. Supply those rows in descending eligible order; the node reverses the collected page. Use a valid token with order keys and a source accepting the matching seek. An index's presence alone does not make the public backward query take this branch: the pinned builder chooses the scanned path without a before token. Keep no-token queries against indexed collections as scanned-path controls. The public tier must verify an accepted seek, not just a nonzero index-read count.

Run each case at two distinct boundaries:

- **Fresh lifecycle:** construct the source and node, initialize, start, consume through EOF, read page information, close and drop.
- **Initialized consumption:** construct, initialize and start outside the measured interval; measure consumption from the first `next()` through EOF, page information and close. This includes the backward cursor's first-call fill. It is not a prefilled-buffer timing.

Consume ordered row values and complete page information identically in every arm. Retain independent expected outputs. `exec_info.iterations` counts public calls, so validate child polling separately. Run the existing limit differential and cursor-node suites for errors, cancellation, retained state, zero limits, overflow and both backward algorithms. Keep their Arc/Mutex/trace observers outside performance runs.

## Public database workload

Use the same three source arms to run public stored-document queries over the same schema and data, including limited/offset reads and indexed and scanned backward pages. Include empty, one-row and 4,096-row collections. Decode and compare rows, cursor tokens and page flags; preserve the distinction that public GraphQL `limit: 0` is unlimited while a directly constructed `LimitNode(Some(0))` stops immediately.

Use GraphQL over localhost HTTP with the Regolith storage backend. Measure complete requests from submission through reading and decoding the response. For every arm/case/block, start an owned fresh server process over a private copy of the same prebuilt database fixture. No target query runs before its first measured invocation; readiness checks only establish that the socket is listening. Data loading and index construction are outside the query interval. This is the first target request on a fresh server, not a machine-cold measurement: OS/file caches are not flushed, and their reuse is recorded.

After that first measurement, run exactly three untimed copies of the same request, then time a batch of 64 further requests on the same server with the same client connection-reuse policy. Keep those repeated requests separate from the first sample. Record actual query/plan caching behavior from the pinned code; do not assume either a fresh plan or a cache hit. Confirm the intended scan/index plan in a separate diagnostic process. Report server process CPU and client wall time separately. Do not infer a first-call improvement from warmed queries or node-only results.

## Collection and reporting

Freeze the source and workload matrix before timing. Use 24 balanced blocks: each of the six arm orders appears four times per cell. Fix node repetitions from an excluded pilot before collecting results; use the same count in all arms. Record raw wall and process-CPU times, repetitions, attempted/completed operations, and every failure or timeout. Normalize only by completed operations. Each fresh repetition constructs and drops its own node; each initialized repetition has its own setup outside the interval. Collect allocation calls, bytes and releases in separate runs of identical work; allocator observers and native-entry counters are absent from timing builds.

Report scalar/original, native/scalar and native/original comparisons by case and boundary, retaining all samples and reversals. Keep node, public-request, first-invocation and repeated-invocation results separate. No subset of favorable cells closes the broader first-call/end-to-end Rust-performance objective.

This adds no language, custody or ABI behavior. It exercises the existing interfaces; the paired specifications and compatibility contracts need no semantic change for this benchmark protocol.
