# Recovered features and guarantees

Use the SF IDs when reviewing a change that could alter which programs the compiler accepts or what their callers receive. Each ID names an obligation from the language design. To find out whether a particular program is supported, follow the ID to its shared `VC-` rules in the [Surface specification](spec/SPEC.md#recovered-feature-coverage-appendix), then check the [CPU profile](../docs/spec/CPU.md) for the entry point you intend to use.

## Coverage and status

The [machine ledger](features.json) records the origin, requirements, milestones, acceptance criteria and evidence for each ID. SF-001 through SF-038 come from the [recovered design](../docs/vive/20-vive-2-design.md). SF-039 through SF-042 cover collections, compiler parallelism, resource protocols and authoring cost. The ledger’s status fields describe the evidence recorded for each entry at the time of review. The [earlier table at `6110b25923`](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/FEATURES.md#coverage-and-status) retains the original gates and limits. Use the [paired references](../docs/spec/README.md) for current admission and the [Surface plan](PLAN.md) for unfinished work.

| If you are changing | Start with |
| --- | --- |
| A type, an expression or an operation that can fail | [Values, ownership and outcomes](#values-ownership-and-outcomes) |
| A task, channel or cancellation path | [Tasks and synchronization](#tasks-and-synchronization) |
| A loop over borrowed elements | [Traversal](#traversal) |
| A compiler pass, public signature or diagnostic | [Lowering and compilation](#lowering-and-compilation) |
| A database adapter or its Rust caller | [Host calls and DefraDB](#host-calls-and-defradb) |
| A performance, proof or token claim | [Evidence and cost](#evidence-and-cost) |

### Values, ownership and outcomes

Start by writing down which values are live on each exit. For example, Core’s `vector_push<T>` transfers the item into the vector on success. On refused growth, the caller still owns the item and the vector still holds its previous elements. A wrapper must expose enough information for its caller to handle both cases. See the [Core push signature](../core/std/owned-vector.md) and the [Surface outcome rule](spec/SPEC.md#vc-003).

The [Core fixture](../core/bench/owned-vector/ownership.vive) gives a vector space for one record. It inserts a record with seed `3`, then tries to insert a second with seed `7`. Each record stores its seed twice, in a tag and in an owned payload. From the repository root, with the [Core tools built](../core/README.md#try-it), run the reference interpreter once with normal growth and once with the fourth allocation refused.

<!-- vive:run -->
```sh
core/.lake/build/bin/vive run core/bench/owned-vector/ownership.vive probe_entry
core/.lake/build/bin/vive run core/bench/owned-vector/ownership.vive probe_entry --deny-allocation 3
```

```text
{"status":"ok","result":14}
{"status":"ok","result":1020}
```

When growth succeeds, the caller pops the second record and reads `7 + 7 = 14`. When growth is refused, the caller can read the returned record (`14`) and pop the original record (`3 + 3 = 6`). The fixture adds `1000` to mark this path, giving `1020`. Both invocations return `ok` because the caller handles the refusal. This example exercises [SF-006](#sf-006) and [SF-039](#sf-039) through the Core interpreter.

| ID | What to trace |
| --- | --- |
| <a id="sf-001"></a>SF-001 | Track the owner of a value and the obligation to finish its protocol separately. Account for both on every exit. [Custody](spec/SPEC.md#vc-004) |
| <a id="sf-002"></a>SF-002 | Keep the backing storage live for every dependent reference. Shared reads may overlap. An exclusive edit needs disjoint access. [Loans](spec/SPEC.md#vc-005) |
| <a id="sf-003"></a>SF-003 | Check whether replacement or reuse invalidates an earlier reference or generation key, including when the backing allocation is still live. [Validity](spec/SPEC.md#vc-006) |
| <a id="sf-004"></a>SF-004 | Identify where relocation, pinning, field layout and the calling convention matter to a host or codec. [Host admission](spec/SPEC.md#vc-013) |
| <a id="sf-005"></a>SF-005 | Check each permission a task uses to transfer a value, share it or hold it across suspension. [Transfer model](../core/Vive/Transfer.lean) |
| <a id="sf-006"></a>SF-006 | List the values, owners and effects on each return path, including writes visible after refusal. [Outcome contracts](spec/SPEC.md#vc-003) |
| <a id="sf-007"></a>SF-007 | Follow duties through record fields, the selected variant arm and generic wrappers. [Aggregate rules](spec/SPEC.md#vc-007) |
| <a id="sf-008"></a>SF-008 | Identify the operation that completes the resource protocol and the operation that frees the storage. Account for every shared owner. [Resource contracts](RESOURCES.md) |
| <a id="sf-009"></a>SF-009 | Distinguish an applied operation, a refusal that returns the request, and an uncertain result that leaves someone responsible for reconciliation. [Protocol model](../core/Vive/ProtocolLibrary.lean) |
| <a id="sf-010"></a>SF-010 | Preserve signedness, domain bounds, intermediate arithmetic failures and explicit conversions when selecting storage. [Numeric rules](spec/SPEC.md#vc-001) |
| <a id="sf-039"></a>SF-039 | Follow the incoming item on failed insertion and the original stored key or value on removal. Account for every initialized element when disposing of storage. [Core collections](../core/std/owned-collections.md) · [Standard modules](../core/std/modules.md) |
| <a id="sf-041"></a>SF-041 | Check each terminal outcome against the resource’s declared protocol and the adapter that implements it. The [resource profiles](RESOURCES.md) include the SSH example. |

### Tasks and synchronization

The enclosing scope is responsible for its children. Start from the [Surface task rules](spec/SPEC.md#vc-008) for what a caller can observe and the [Core task library](../core/std/sync.md) for how results are delivered.

| ID | What to trace |
| --- | --- |
| <a id="sf-011"></a>SF-011 | Give children shared reads or disjoint edits. Identify when the parent regains conflicting access. |
| <a id="sf-012"></a>SF-012 | Track the lifetime of the job even when its observation moves or is discarded. Storing observations in scoped collections is a design goal. [Lexical task fixtures](tests/component/test_scoped_tasks.py) |
| <a id="sf-013"></a>SF-013 | Follow a completed linear result through join, cancellation and scope exit. Identify who recovers a result the caller has yet to observe. [Typed jobs](../core/std/tasks.vive) |
| <a id="sf-014"></a>SF-014 | Trace the cancellation request, its acknowledgement and the point at which the target stops using the buffer. Release each grant and operation tag at its specified event. [Cancellation](spec/SPEC.md#vc-009) |
| <a id="sf-015"></a>SF-015 | Identify the release that publishes a payload, the matching acquire that permits a read and the generation each observes. [Publication model](../core/Vive/Publish.lean) |
| <a id="sf-016"></a>SF-016 | Resolve handles and mapped addresses to the storage they access before deciding that two edits are disjoint. [Backing identity](spec/SPEC.md#vc-005) |
| <a id="sf-017"></a>SF-017 | Check safety at each step of a protocol. For a progress claim, name the accepted network, bounds and fairness assumptions. [Typed waits](../core/std/sync.md#check-for-deadlock) |

### Traversal

The [serial byte visitor](tests/libraries/scoped-byte-traversal/source.vive) computes the original index before lending a one-byte window to the helper. A late bounds failure preserves earlier writes. A helper that writes and then refuses leaves that write visible. The [fixture](tests/libraries/scoped-byte-traversal/README.md) checks the resulting bytes and has a separate debugger trace for the actual calls. The [parallel traversal proposal](spec/SPEC.md#vc-014) adds obligations around splitting, joining and refused spawns.

| ID | What to trace |
| --- | --- |
| <a id="sf-018"></a>SF-018 | On normal completion with positive chunk width, each original index is visited exactly once through a disjoint editable loan. [Core traversal model](../core/Vive/ScopedTraversal.lean) |
| <a id="sf-019"></a>SF-019 | At a serial threshold or refused spawn, account for work already completed and every remaining index. Keep each element reference within the visitor’s lifetime. [Rust adapter study](../core/bench/defradb-slices/README.md) |
| <a id="sf-020"></a>SF-020 | Follow the split, the independent edits and the return of the parent’s access in the [finite split-view program](../core/examples/split-view.vive). |
| <a id="sf-021"></a>SF-021 | When eliding an idle child, preserve active sibling work and the combined success or failure. [Original fork case](../docs/vive/20-vive-2-design.md#implemented-scoped-slice-traversal) |
| <a id="sf-035"></a>SF-035 | The proposed Surface connector must supply the callback, element loans and original indices required by the [Core traversal Plan](../core/spec/SPEC.md#vc-014). |

### Lowering and compilation

Inspect the [Surface–Core interface](CORE_INTERFACE.md) for the procedure and host path involved. Start from the source contract, follow the emitted places through both Core exits, and check how the caller observes the result.

| ID | What to trace |
| --- | --- |
| <a id="sf-022"></a>SF-022 | Resolve calls, loops, forks and returns with the required places and library laws. Map errors back to the source operation. [Admission](spec/SPEC.md#vc-015) |
| <a id="sf-023"></a>SF-023 | A missing safety premise requires rejection. When an optimization premise is missing, retain the check and its failure behavior. [Optimization](spec/SPEC.md#vc-016) |
| <a id="sf-024"></a>SF-024 | Track typed indices and replayable lowering through passes with explicit work budgets. The earlier Rust/LLVM implementation is described in the [recovery note](../docs/vive/20-vive-2-design.md#lowering-and-performance-policy). |
| <a id="sf-025"></a>SF-025 | When erasing a static fact, preserve observable cleanup, allocation and synchronization on every path. [Cleanup model](../core/Vive/Cleanup.lean) |
| <a id="sf-026"></a>SF-026 | Share a generic body only where layout, effects, cleanup and selected implementations agree. Check observable callback identities and the cost of any stubs. [Sharing model](../core/Vive/Shape.lean) |
| <a id="sf-037"></a>SF-037 | Include every dependency, access mode, effect, layout and outcome used by an importing caller in its public contract. Recheck dependent callers when those facts change. [Module interfaces](spec/SPEC.md#vc-012) |
| <a id="sf-040"></a>SF-040 | Compare diagnostics, invalidation and results across worker counts and cache states. Measure CPU time and peak memory, including small projects. [Parallel checking design](../docs/vive/08-parallelism.md) |

### Host calls and DefraDB

For an ordering change, start with the [Surface worker](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/index_order_prefix/ordering.vive). It compares the query paths with the index fields and returns `0` for unusable, `1` for forward and `2` for reverse. Follow the [member map](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/index_order_prefix/members.txt) into the [Rust caller](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/index_order_prefix/borrowed.rs) to see how the planner consumes the decision. The [port guide](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/README.md) describes the current split of work for each component.

| ID | What to trace |
| --- | --- |
| <a id="sf-028"></a>SF-028 | Compare ordering codes and K-means updates at their actual callers, including original indices and refused spawns. [Ordering integration](../core/bench/defradb-ordering/integration/direct/README.md) · [K-means study](../core/bench/defradb-slices/README.md) |
| <a id="sf-029"></a>SF-029 | Preserve recursive eligibility, scoring, ties, errors and fallback through index selection. [Index ranker](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/index_ranker/rank.vive) |
| <a id="sf-030"></a>SF-030 | In the proposed probe controller, match the begin and step decisions, limits, observation order, snapshot and capacity refusal. The host owns cursors and I/O. [Probe design](../docs/vive/19-defradb-language-design.md) |
| <a id="sf-031"></a>SF-031 | When normalizing scan bounds or residual predicates, preserve candidate identity, multiplicity, ordering, continuations and visible-row limits. [Original port contract](../docs/vive/research/defradb-2026-10-25/first-port-contract.md) |
| <a id="sf-032"></a>SF-032 | Follow resource ownership through partial initialization, callbacks, uncertain commit, cancellation and shutdown. [Transaction cursor model](../core/Vive/TxnCursor.lean) |
| <a id="sf-033"></a>SF-033 | Product parity requires compatibility, persistence, recovery and mixed-node tests on matched deployments. Compare size and speed for the complete bundles. [Acceptance criteria](../docs/vive/10-defradb-parity.md) |
| <a id="sf-034"></a>SF-034 | The generated Rust binding must lend the host projections for the duration of the call and return the declared result on each exit. [Native bindings](../core/tools/native.md) |
| <a id="sf-036"></a>SF-036 | Exercise accepted and rejected source through the actual host path. Cover overlapping edits, read-only mutation and loans that would escape the call. [Integration testing](TESTING.md) |

### Evidence and cost

| ID | What to report |
| --- | --- |
| <a id="sf-027"></a>SF-027 | Match useful work and behavior against idiomatic safe Rust or C++ and retain tuned controls. State whether timing covers a kernel, a complete call or an application. Report build and deployment costs at the same scope. [Benchmark guide](../benchmarks/README.md) |
| <a id="sf-038"></a>SF-038 | Identify the source revision, the exact theorem and its assumptions, and the native or host stages exercised separately. [Recovery provenance](../docs/vive/20-vive-2-design.md#provenance-and-proof-boundary) |
| <a id="sf-042"></a>SF-042 | The minimum target is a median Surface/Core token ratio of at most 0.50 for both matched source and complete agent tasks. Include failed attempts and repairs, preserve behavior and success, and continue improving beyond the minimum. [Protocol and results](TOKENS.md) |

## No-loss review

Name the affected SF IDs and follow their [shared rules](spec/SPEC.md#recovered-feature-coverage-appendix) into both layers. Choose an accepted case and a rejection or refusal that would expose a lost guarantee. State the expected observations independently, including the caller’s retained values and any writes. Record which source, Core, native and host stages actually ran.

When evidence changes, update the owning rule or fixture and the relevant [ledger entry](features.json). Keep the original recovery reference and give a superseded obligation an explicit disposition. The [spec maintenance workflow](../docs/spec/README.md#choose-the-change-path) covers updates to the mapping and generated appendices.
