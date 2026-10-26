# DefraDB parity, evidence, and the acceptance system Vive needs

Research snapshot: 2026-10-25. This memo records source analysis plus inspection of upstream CI results; subsequent local executions of five focused query cases are recorded separately in [semantic-probes.md](semantic-probes.md). No Vive database port was built. The central recommendation is to build a **three-way differential acceptance system** before replacing the first planner pass: frozen Rust, Rust with the Vive component, and the explicitly named Go compatibility baseline. Keep a separate forward-compatibility lane against current Go.

## 1. Four identities must stay separate

| Role | Exact identity | Consequence |
| --- | --- | --- |
| Current Rust source inspected | `76e33a06a85d4e5108a59f2aac92070df70e51de` | All Rust source references below use this snapshot. |
| Current Go source inspected | `a19570c8200a4e4d98fb572183157e828379cb98` | This is the user-linked repository's current default-branch source. |
| Go runtime oracle selected by Rust | `53f0e76a32d1761e3396a88ce607ebc3e37baa5a` | Rust's `GO_COMPAT_COMMIT` spells the short form `53f0e76a3`; CI builds it from source because the tag is empty. |
| Go FFI test-client/corpus oracle | `c4b4e2c623b8c25e22f7972370bf2ffdcdfd30d1` | Independently pinned chore branch containing `tests/clients/rustffi`; not interchangeable with either Go runtime above. |

The code itself explains the independent pins: moving the runtime baseline must not silently change the FFI test corpus and its pass rate. `ffi-test run` checks the client checkout before execution. See [version constants, lines 3–26][version] and [FFI execution, lines 20–41][ffi-run].

The old Vive measurement snapshot is a fifth identity: Rust `53981f6b4b1b73bdcb5acfa793e49c1aeca01b14`. Its binary-size and scalar-FFI results cannot be relabeled as measurements of current Rust HEAD. This is explicit in local `docs/vive/10-defradb-parity.md:7–14` and `docs/vive/results/defra-counter-ffi.json:2–4`.

The gap is substantive. GitHub's [comparison of pinned-runtime Go to current Go][go-drift] reports 68 commits ahead. These include fixes for duplicate counter application, group-field dependencies without selection, secondary relation-ID filters, atomic `SaveDocument`, and C-binding lifetimes. That observation does **not** establish that current Rust lacks those fixes; it establishes that passing tests against the older Go runtime cannot prove equivalence to all current Go behavior.

**Design implication:** compatibility is an explicit product contract, not a language semantic accident. A compiler must preserve the chosen program's meaning; it should not bake a particular database's historical bug into a universal language rule. Track intentional compatibility differences separately from candidate regressions.

## 2. What actually ran upstream

Read-only GitHub API inspection found the exact Rust HEAD's [CI run 40167502467][ci] completed successfully on 2026-10-25 at 06:12:16 UTC. It also had successful Performance, macOS, Native consumer, and Artifacts workflows. Job logs were retrieved through the GitHub connector; no suite was rerun locally.

| Exact-head upstream job / step | Observed log summary | What the observation establishes |
| --- | --- | --- |
| [Integration (go-compat)][ci-go], native integration selection | 221 run, 221 passed, 436 skipped | Selected Rust-authored native-harness tests ran against the pinned Go runtime. |
| Same job, conformance parity selection | 17 run, 17 passed, 48 skipped | Selected cross-runtime distributed scenarios completed. |
| [Integration (rust)][ci-rust], basic | 37 run, 37 passed, 19 skipped | Rust basic selection completed. |
| Same job, core suites | 294 run, 294 passed, 199 skipped | Rust query, ACP, NAC, encryption, identity, backup, FTS/vector and selected regressions completed. |
| Same job, P2P | 80 run, 80 passed, 37 skipped | Selected Rust P2P integration completed. |
| [Integration (one-worker)][ci-one] | 128 run, 128 passed, 55 skipped | Basic/query selection ran with `DEFRA_WORKERS=1`. |
| [Conformance][ci-conf] | 37 run, 37 passed, 34 skipped | Selected behavioral conformance completed. |
| [WASM Build Check][ci-wasm] | Four outputs: 74, 2, 6 and 4 passed; no failures in those outputs | Browser tests and hosted-relay test steps executed, beyond merely compiling a Wasm target. |

Do not sum these into a unique-test count: some suites intentionally repeat cases under different runtime/configuration choices. Many skips are the complement of a name filter, not known failures or unsupported behavior. Preserve selected IDs, multiplicity, runtime, feature set and retry outcomes when reporting coverage.

The workflow explicitly excludes five Go ACP link-policy tests while running `-- go_`; see [CI lines 501–523][ci-selection]. Its FFI-client step only verifies the pin resolves on GitHub; it does not execute the entire Go FFI corpus. That corpus has its own tool. A successful workflow therefore supports a strong but bounded interoperability claim, not blanket full parity with current Go.

The exact go-compat log confirms that the selection includes `go_cross_runtime_crud_and_query_equivalence`, `go_cross_runtime_block_cid_equivalence`, `go_cross_runtime_index_key_ordering`, `go_lens_migration_http_parity`, and encrypted mixed-node replication cases. The evidence is not merely that test wrappers exist in source.

The Performance workflow also succeeded, but its `Compare with main` job was skipped on this push. A green benchmark workflow is evidence that measurement completed; it does not by itself establish an improvement or absence of regression. The footprint/performance research track inspects its actual artifacts separately.

## 3. The test architecture is valuable, and has precise limits

### Native dual-runtime tests

`for_each_runtime!` generates two tests from the same body, one launching a Rust node and one a Go node. `for_each_p2p_topology!` generates Rust/Rust, Go/Go and mixed Rust/Go topologies. This lets a behavioral fixture isolate runtime-specific failures without duplicating expected behavior. The harness keeps out-of-process execution independent of the candidate compiler. See [macros, lines 81–183][native-macros].

There is also direct comparison: `assert_query_equivalent` asks both clients for a response and uses `assert_eq!` on the resulting JSON. Actual fixtures exercise integer extremes, optional fields, strings, blobs, JSON, sorting, filters, pagination, aggregates, mutation results and relations. [Comparison helper][comparison], [cross-runtime query fixtures][query-fixtures].

**Important scope correction:** those are comparisons of normalized **data JSON**, not the entire HTTP or CLI contract. The pinned external `defra-harness` is a CLI-based client. It removes a Go CLI header and returns the `data` member, discarding the surrounding envelope when present. Its error helper explicitly normalizes Rust's nonzero CLI exit against Go's successful exit with an `errors` array. [Pinned harness source, lines 83–154][harness-normalization]. This is a useful semantic adapter, but a port needs additional raw HTTP status/envelope, raw CLI exit/output, and FFI ownership tests. Do not claim those from data equality.

### Go's independent corpus

The current Go checkout contains 1,027 `*_test.go` files under `tests/integration`, with 3,536 source-declared top-level `Test*` functions by a simple source inventory. Of those declarations, 1,066 are under query, 416 index and 271 explain. These are **inventory counts**, not executed tests, unique semantic obligations, or the separately pinned FFI corpus's counts. Build tags, helper expansion and multiplier choices change execution.

`TestCase` executes an ordered action sequence and supports client, mutation, database, ACP, version and multiplier restrictions. It also permits `FlakeRetries`, where a later successful attempt makes the case pass. These options are legitimate but must be recorded in the acceptance manifest. [Go test-case model, lines 27–121][go-case], [retry implementation][go-retry].

The FFI tool runs `go test -json -count=1 -tags=rust_ffi`, discovers packages separately and stores test outcomes. It is a practical route for testing a hybrid database without rewriting the Go oracle. [Runner, lines 64–90][ffi-runner]. However, an empty package discovery returns success, and zero-test summaries can display 100% through a default division result. A new acceptance driver must explicitly require the intended test IDs to execute, not trust process success or a green percentage. [Empty package handling, lines 40–49][ffi-run], [summary rendering, lines 140–149][ffi-empty]. This is an evidence qualification, not a request to modify the upstream tool during this study.

### Formal models and executable bindings

The Rust repository distinguishes functional/algebraic Lean models from temporal/distributed TLA+ models, and explicitly says neither by itself proves overall convergence. Its conformance registry distinguishes **Behavioral**, **Contract** and **Boundary** obligations. Boundary means assumed, not proved against the binary. Source anchors and red/green negative models help detect vacuous specifications. [Formal-methods overview, lines 3–13 and 105–122][proofs], [binding registry][registry].

The same documentation admits current retry-era gaps, engine OCC boundaries, remote-provider assumptions, bounded model instances, and float-counter non-associativity. Some headline counts are historical within the document; use actual registry entries and executed logs rather than reciting a global proof count. The older consistency survey labels itself pre-Regolith historical evidence. [Current gaps, lines 68–82][proofs-gaps], [boundaries, lines 183–210][proofs-boundaries], [historical survey disclaimer][historic].

Vive should adopt this split: compiler soundness, model law, generated-code conformance, and deployed system behavior are different gates. A Lean proof over Vive's modeled machine is not evidence that a C ABI pointer, foreign allocator, OS cancellation or external storage adapter satisfies its assumptions.

## 4. First planner-port acceptance matrix

Use the unchanged Rust parser, schema resolver, database and executor around the first Vive planner slice. This isolates the language/ABI/pass behavior before introducing a second storage or network stack. A pure planner output can be structurally compared, but the decisive oracle is execution against identical snapshot data.

| Obligation | Concrete test family and distinguishing case | Why a value-only happy path misses it |
| --- | --- | --- |
| Preserve residual filters | Relation inversion plus scalar `genre` and `rating` filters; only The Firm should match. [Existing regression][planner-and] | Selecting an index or inverting a join can accidentally drop one conjunction. |
| Preserve parent/child scope | A parent qualifies because one child meets rating threshold; its projected child list still includes lower-rated children, sorted separately. [Existing regression, lines 222–259][planner-scope] | Predicate pushdown can change the meaning of a projection even if parent membership is right. |
| Index fallback | JSON `_nlike` and literal array equality with available but unsuitable indexes. [Existing regression][fallback] | An index match is not proof the index implements that operator. Falling back to a scan preserves valid queries. |
| Keep type-error semantics | JSON ordering against a boolean yields the named condition-type error. [Fallback regression, lines 128–143][fallback] | An optimizer must not make an invalid query silently return no rows. |
| Ordering and pagination | Nulls, duplicate sort keys, ASC/DESC, limit/offset, nested child order; retain order where contractual. [Cross-runtime fixture, lines 115–131][query-fixtures] | Comparing unordered sets conceals a bad top-K or offset boundary. |
| Index use without plan-text lock-in | Compare results plus observed positive index fetches. [Cross-runtime indexes, lines 114–137][index-evidence] | Exact plan strings reject legitimate optimizer improvements; results alone can accept a catastrophic scan regression. |
| Streaming/subscriptions | Indexed filter: one matching and one nonmatching insert produces exactly one event. [Subscription regression][subscription] | A static query passes even if the stream duplicates, misses or leaks events. |
| Schema/index epoch | Plan on a snapshot, then create/drop/rebuild an index or change schema before use; replan or retain a valid snapshot contract. | A plan can be correct in isolation and invalid when metadata changes. This is a proposed new test, not a verified current guarantee. |
| Authorization | Same plan/data under denied and allowed identities, including nested joins, aggregates, subscriptions and `_commits`. | Filtering unauthorized rows after aggregation can leak information. This is a dedicated semantic gate, not a generic “effects” claim. |
| Errors and bounded work | Excessive query depth/width/filter recursion, exhausted budget, cancellation before and during execution, malformed foreign input. | Successful rows do not establish bounded memory, termination, correct cleanup or error envelopes. |

Run each candidate against both fixed fixtures and generated finite databases. For generated cases, freeze seeds and shrink failing inputs; enumerate small combinations of null/missing/array/scalar values and filter operators. Metamorphic laws should have explicit preconditions: adding an unused projection field must not change row membership; adding a supported index must preserve results; `filter(p AND q)` may equal sequential filtering only when the language's null/type/error evaluation rules permit it. Do not assume arbitrary SQL laws apply to this DQL dialect.

Keep plan legality, semantic equivalence and physical cost separate. First show the plan references valid fields/indexes with valid ownership. Then show identical observable behavior. Then measure planner latency, plan allocations, executor latency and data-read counts. An identical tree is a useful initial differential check, not the final definition of correctness.

## 5. The scheduler acceptance system must observe obligations

The database already has a decisive durability-style test: collect acknowledged writes, kill the process, reopen the same disk store, and require every acknowledged sequence number to remain visible. [Crash/reopen regression, lines 62–147][crash]. Its strength is observing the external promise, not merely a successful internal function return.

For a future Vive scheduler or resource runtime, apply that pattern to each ownership boundary:

1. Cancel before admission: no work starts and no reservation leaks.
2. Cancel after admission/before first poll: ownership still reaches a terminal state.
3. Cancel while waiting for a child/storage/provider: wakeup, response and cancellation races cannot double-release or leave a waiter permanently parked.
4. Drop the caller after a committed mutation: the external cancellation cannot undo the acknowledged commit or suppress required post-commit recovery work.
5. Panic/error within a callback: the caller receives a terminal outcome; FFI unwinding follows the documented boundary policy.
6. Shutdown with queued and running work: queued jobs have explicit outcomes, running jobs cannot outlive resources they borrow, and persistent recovery responsibilities survive restart.
7. One worker and multiple workers: both preserve the same allowed outcomes, while scheduling order itself need not be identical.

These are proposed tests. They should be deterministic state-machine tests first, then process-level fault tests around a real hybrid node. Small model checking gives interleaving coverage; real process tests establish that the implementation actually follows the modeled transitions. Thread counts, heartbeat messages or a deadlock-free happy path alone do not discharge any of these obligations.

## 6. Evidence gates for the language project

| Stage | Exit evidence | Excluded claim |
| --- | --- | --- |
| Boundary prototype | Roundtrip structured plans, explicit ownership/error behavior, no borrowed data retained after its permitted lifetime, equivalent one-shot planner results | No database-performance or complete-parity claim. |
| First pure pass in live Rust | Differential fixtures and generated cases through unchanged Rust executor; raw ABI stress and failure tests | No new runtime/scheduler guarantee. |
| Complete planner | Existing Go FFI query/index/explain corpus at named client pin, raw API lanes, metadata invalidation, limits and allocation measurements | No storage/CRDT/network rewrite claim. |
| Scheduler slice | Deterministic concurrency tests, one/many-worker equivalence, cancellation/shutdown/fault injection through actual node | No distributed convergence from thread safety alone. |
| Stateful application slices | Canonical bytes/CIDs, CRDT laws plus replay deduplication, transaction and crash/reopen behavior | No full target support from native success. |
| Full deployment | Named complete feature bundles, native and actual browser/mobile tests, mixed Go/Rust/Vive nodes, recovery/migrations, whole installed footprint and representative performance | No size win based on omitted features or a bare kernel. |

Record candidate source commit, baseline source commits, exact features, toolchains, target, dataset, test IDs, skips, attempts, raw outcomes and comparator policy. A checksum of source is unnecessary here; Git identities and explicit changed files are sufficient source provenance. Preserve compact results, not just dashboard status.

The current Vive documentation already correctly says its scalar counter FFI comparison only checks an `i64` boundary and uses the unchanged upstream encoder; safe spans and full FFI/header/integration parity are not implemented. That prior success should be used as the smallest stepping stone, not counted again as a planner or complete CRDT result. Local `docs/vive/15-defra-baselines.md:169–175`, `docs/vive/results/defra-counter-ffi.json:54–61`.

### Language decisions this acceptance design should force

| Required capability | Minimal language/compiler consequence | What can remain a library or tool |
| --- | --- | --- |
| Call a planner safely from Rust | Closed foreign layouts; explicit borrowed/owned spans; visible error return; compiler-generated adapters that cannot silently retain a short-lived borrow | C ABI transport, arena allocation strategy, versioned plan schema |
| Preserve externally observable semantics | One semantic contract for numeric operations, null/missing variants, evaluation order and error propagation across backends/profiles | DQL operators, codecs and compatibility policy |
| Make resource failures testable | Ownership transfer and completion semantics must be explicit enough to inject cancellation at a suspend point | Test scheduler, virtual clock, scripted storage/provider failures |
| Compare optimizers without freezing their internals | A typed plan representation whose legality and observable evaluation can be checked independently | Canonical diagnostic rendering and baseline interpreter |
| Prove a model applies to generated code | A small inspectable lowering boundary and generated interface manifest | Conformance driver and model-to-code traceability records |
| Attribute actual language benefit | Stable build profiles, target/capability manifests and inspectable foreign retention | Benchmark runner, allocation tracer and binary section analysis |

These are capabilities to validate, not a mandate for database-specific keywords. Tagged unions, ownership, ordinary interfaces and structured errors can express most of them. The test suite should decide whether a more specialized effect/resource mechanism earns its complexity.

## 7. Measurement design after semantic gates pass

For each same-capability Rust and hybrid artifact, measure cold start, peak and steady RSS, complete installed bytes (including foreign runtimes and required sidecars), build time, planner-only latency, request p50/p95/p99, throughput at matched load, allocations, data/index reads and cancellation cleanup latency. Separate tiny planning cases, deep/wide relations, selective/unselective filters, suitable/unsuitable indexes, aggregate-heavy queries, and streaming subscriptions. Keep cold/warm caches separate.

A mixed implementation retaining Rust/Tokio/Regolith may first improve code organization or prove interop without shrinking a complete artifact. That is still useful evidence. Measure the marginal bytes and CPU of the replaced slice, but reserve the product claim for the whole same-capability deployment. A smaller standalone Vive planner library does not imply a smaller database if both copies or both runtimes remain linked.

The existing Vive report's 20% footprint and 5% throughput figures are explicitly provisional acceptance targets (`docs/vive/10-defradb-parity.md:42–48`), not demonstrated gains. Keep them provisional until representative workload variance and implementation cost justify them. The language decision should be driven by the Pareto frontier of correctness, agent task success, compile feedback, footprint and useful work; aggregate scores can hide a failing hard requirement.

## Source references

[version]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/defra-version/src/lib.rs#L3-L26
[go-drift]: https://github.com/sourcenetwork/defradb/compare/53f0e76a32d1761e3396a88ce607ebc3e37baa5a...a19570c8200a4e4d98fb572183157e828379cb98
[ci]: https://github.com/sourcenetwork/defradb.rs/actions/runs/40167502467
[ci-go]: https://github.com/sourcenetwork/defradb.rs/actions/runs/40167502467/job/121092177796
[ci-rust]: https://github.com/sourcenetwork/defradb.rs/actions/runs/40167502467/job/121092177798
[ci-one]: https://github.com/sourcenetwork/defradb.rs/actions/runs/40167502467/job/121092177764
[ci-conf]: https://github.com/sourcenetwork/defradb.rs/actions/runs/40167502467/job/121092177709
[ci-wasm]: https://github.com/sourcenetwork/defradb.rs/actions/runs/40167502467/job/121091475506
[ci-selection]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/.github/workflows/ci.yml#L501-L523
[ffi-run]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/tools/ffi-test/src/commands/run.rs#L20-L49
[ffi-empty]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/tools/ffi-test/src/commands/run.rs#L140-L149
[ffi-runner]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/tools/ffi-test/src/runner.rs#L64-L90
[native-macros]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/tools/integration-test/src/lib.rs#L81-L183
[comparison]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/tools/integration-test/src/cross_runtime.rs#L4-L19
[query-fixtures]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/tools/integration-test/tests/basic/cross_runtime_queries.rs#L75-L201
[harness-normalization]: https://github.com/sourcenetwork/backbone/blob/7d67ddbbb0d3d671b95dfe322b920e2e943c1daa/crates/defra-harness/src/client/mod.rs#L83-L154
[go-case]: https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/tests/integration/test_case.go#L27-L121
[go-retry]: https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/tests/integration/flake_retry.go#L26-L53
[proofs]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/proofs/README.md#L105-L122
[registry]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/proofs/src/registry.rs
[proofs-gaps]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/proofs/README.md#L68-L82
[proofs-boundaries]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/proofs/README.md#L183-L210
[historic]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/proofs/survey/CONSISTENCY.md#L1-L6
[planner-and]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/tools/integration-test/tests/query/planner_4656.rs#L53-L84
[planner-scope]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/tools/integration-test/tests/query/planner_4684.rs#L222-L259
[fallback]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/tools/integration-test/tests/query/index_fallback_4633.rs#L80-L143
[index-evidence]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/tools/integration-test/tests/query/cross_runtime_indexes.rs#L114-L137
[subscription]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/tools/integration-test/tests/query/planner_4684.rs#L116-L170
[crash]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/tools/integration-test/tests/basic/regolith_crash_reopen.rs#L62-L147
