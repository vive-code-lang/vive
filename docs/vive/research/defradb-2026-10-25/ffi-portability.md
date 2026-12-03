# DefraDB → Vive: Rust/C interop and portability

Research snapshot: 2026-10-25. This is a source audit and a proposed integration design, not a port or a performance result. No build, runtime test, sanitizer, target cross-compile, or release-artifact inspection was performed in this subtask.

Source pins:

- Rust: `sourcenetwork/defradb.rs` at `76e33a06a85d4e5108a59f2aac92070df70e51de`.
- Go: `sourcenetwork/defradb` at `a19570c8200a4e4d98fb572183157e828379cb98`.
- Vive: local source at `24c01c056e8c6a5c406d775234351200fd46a930`.
- Rust's declared compatibility target is the separate Go commit `53f0e76a3`; the Go FFI-client corpus is independently pinned to `c4b4e2c623b8c25e22f7972370bf2ffdcdfd30d1`. Neither is interchangeable with latest Go HEAD. [R1]

## Recommendation

Make Rust interoperability an explicit, small C calling boundary generated from a checked interface. Initially call a synchronous, pure Vive planner component from the existing Rust query worker. Keep Rust responsible for GraphQL parsing, collection snapshots, storage probing, authorization, query execution, transaction completion, and network/runtime lifetime.

Do not first expose a Rust `Planner`, `Box<dyn PlanNode>`, `Future`, `Arc`, `String`, or `Vec` as a Vive object. The current planner contains service objects, and its plan nodes own asynchronous state with a task-local mutation protocol. Exporting their physical Rust representation would make Vive depend on an unstable, unverified implementation ABI. The Rust Reference explicitly distinguishes layout from calling convention, gives Rust-layout types only limited guarantees, and gives closures no layout guarantee. A matching-looking struct is not enough. [R2] [R3] [E1] [E2]

The application demands **ownership-aware interop**, not a built-in Rust runtime. The hard parts are borrowed bytes, which task may use a value, when a foreign call can wait, how callbacks retire, and which allocator releases returned memory. These are visible in today's implementation and should shape the core language. HTTP, Tokio, OPFS, libp2p, and Secure Enclave adapters remain libraries.

## What the repositories actually expose

| Boundary | Observed shape | Consequence for Vive |
|---|---|---|
| Go C entry points | `ExecuteQuery(uintptr_t node, char *query, uintptr_t identity, char *operation, char *variables)`; node/transaction values are `runtime/cgo.Handle` tokens. [G1] [G2] | A foreign integer can be a resource handle, not an address or a scalar domain. Its lifetime and authority need a wrapper. |
| Go results | `Result { int status; char *error; char *value; }`; `C.CString` allocates results, caller frees with C `free`. [G4] [G5] | Imported strings have an allocator-specific destructor. |
| Rust C entry points | `exec_request` accepts node token plus NUL-terminated query/identity/variables/batch strings and returns `FfiResult`. `exec_request_async` additionally accepts C function pointer and opaque context. [R4] | Synchronous and asynchronous entry points have materially different borrow and thread contracts. |
| Rust results | `#[repr(C)] FfiResult`; `CString::into_raw`, with `defra_free_string` reconstructing `CString::from_raw`. [R5] | Never release a Rust result by copying the Go wrapper's `free` rule. The pointer's element type does not identify its allocator. |
| Rust transactions | `NewTxnResult` returns an allocated transaction-ID string; Go `NewTxnResult` returns `uintptr_t txnPtr`. [R5] [G3] | The APIs are adapters, not interchangeable binary headers. |
| Browser API | `wasm-bindgen` `DefraClient`; `JsValue` conversion through `serde-wasm-bindgen`; async JS-facing methods. [R6] | Browser deployment is a different host adapter, not native C FFI plus a different target flag. |
| Embedded Rust API | Uses `Arc` service ownership and an explicit worker pool/network `Edge`; native and browser instantiate different runtimes. [R7] [R8] | Reuse host runtime capabilities; avoid installing another scheduler to call a pure planner. |

The Rust source says its FFI matches Go, but both the functions and option layouts have evolved. Go's `NodeInitOptions` begins with path, listening-address, retry-interval, peer and identity fields; Rust begins with path, `in_memory`, backend, signing fields and key spans. Their transaction results differ too. Rust's FFI oracle has a separately pinned Go bridge which installs the generated Rust header and library. Thus observed compatibility is mediated by a maintained client, not C struct coincidence. [G3] [R5] [R1] [R9]

## A request crosses several distinct ownership boundaries

The native asynchronous request path is concrete:

1. `exec_request_async` creates a `Reply`, then reads all foreign strings into owned Rust `String`s before returning. The safety comment specifically limits borrowing of input strings to the entry call. [R4]
2. `prepare` checks node access, constructs request identity/signing context, handles subscription setup, and returns a query executor plus owned request. [R4]
3. `execute_then` schedules the work on the node's pool. A `Reply` eventually transfers its `FfiResult` strings to the callback. [R4] [R10]
4. On panic, rejected admission, task drop, or shutdown before a normal response, dropping an unsent `Reply` invokes the callback with an error. The `sent` bit is set before the normal call, so the intended completion rule is exactly once. [R10]
5. The callback runs on the worker that finished the work, except early failures/subscriptions can respond inline on the original caller thread. A callback cannot assume one fixed executor or that it will only run after the entry point returns. [R4] [R10]

A Vive wrapper therefore needs a terminal-obligation value: after accepting a completion capability, every local outcome consumes it by success or failure. This is a close match for Vive's checked resource/custody work; it is not ordinary memory reclamation. A borrowed callback environment cannot die at the end of the initiating scope while its request is still admitted. A callback which can run inline must also be safe before the initiating function returns. [V1]

Exactly-once callback delivery is a local ownership statement. It does not imply exactly-once document mutation, successful durable commit, or exactly-once remote delivery. That distinction belongs in the API contract and in the test oracle.

## Thread affinity and blocking are part of an FFI type

`call::run` moves a **factory** to a chosen worker, then creates its future there. The factory is `Send + 'static`; the created future only needs `'static`, not `Send`. This is an important shape: transfer the inputs, construct the task-local future on its execution owner, and leave that future there. Returning values are `Send`. [R11]

Synchronous foreign calls park the foreign caller's thread; they must not park a DefraDB worker. A synchronous reentrant call from a callback on a worker is rejected. Async reentry is supported: on a worker, admission itself becomes a local task; on a plain thread, the caller may wait for pool room. “Async returns immediately” is therefore too imprecise: result waiting and admission waiting differ. [R11]

Network calls use the separate process-lifetime `EdgeRuntime`; data-path calls use the node pool. The native edge wraps Tokio while the browser edge wraps the JS event loop, and blocking APIs are unavailable there. The existing application already isolates these concerns behind `Edge`. [R7] [R8]

For Vive, an imported function's checked summary should express at least:

- Borrowed inputs used only during call, versus inputs copied or moved into retained work.
- Calling/finishing execution owner: any foreign thread, the current worker, a named host executor, or a callback that may execute inline.
- Whether admission or execution may block an OS thread.
- Whether the call can reenter user code before returning.
- Which completion capability is consumed and what cancellation means.

This does not require every user to write these annotations repeatedly. The generated library binding should package them once. A call site then sees an ordinary pure function or an owned asynchronous operation.

## Resource closing is stronger than dropping an `Arc`

Rust's node registry deliberately separates its owning `Arc` from the reference used for lookup. Its comment explains why: a removed lock-free map entry can be retired for later reclamation, but `node_close` needs to release the store and on-disk lock at removal, not at an arbitrary reclamation time. [R12]

`node_close` removes subscriptions, stops GraphQL background services, removes the node, awaits background/P2P shutdown, closes the event bus/database, and finally drops the state. [R13] Transaction commit and rollback both declare the transaction ID unusable after completion. [R14] These are resource protocols and state transitions; a GC or reference count alone cannot provide their semantics.

Vive should represent a `Node`, `Transaction`, `Subscription`, and pending foreign completion as distinct resources with distinct terminal operations. Do not infer transaction success from “handle was freed.” Preserve a failure outcome when close or commit fails. For the first pure planner slice, avoid importing any of these resources: Rust already owns the necessary transaction and request lifetimes.

## Subscriptions reveal three different forms of completion

The event subscription API is non-blocking polling with four states: event, error, empty-but-open, and closed. It reports a dropped-event count so the caller can resynchronize. GraphQL subscriptions instead create a bounded 256-result channel and an event-processing service; their polling path reports already-serialized results with a zero dropped count. Do not collapse these into one stream abstraction that silently loses overflow information. [R26] [R27]

`close_graphql_subscription` removes the handle, calls `service.stop()`, unsubscribes and returns success. `Service::stop()` requests abort; the distinct `Service::stopped()` waits until the task has ended and released its captures. An ordinary `Task` is different again: dropping it leaves its work detached, whereas dropping a `Service` stops it. A language-level resource signature must distinguish requested cancellation, joined termination, and detached ownership. The word “close” or the presence of a destructor does not settle this. [R26] [R28]

For a future Vive stream bridge, a borrowed batch can remain valid only until the next poll/release. A queued callback must either own its batch or keep an explicitly pinned owner alive. A release receipt may acknowledge local disposal, while a resynchronization flag signals that event completeness was lost; these are separate outputs. A slower consumer must not cause an unbounded queue merely because the foreign API is easier to expose that way.

## Bytes, strings, codecs and native representation must remain separate

The existing C interface is ergonomic but conversion-heavy: owned strings are created on input; JSON is parsed; the response is serialized to JSON; `CString` storage is allocated; the foreign caller commonly parses it again. That may be appropriate at an application boundary, but is a bad per-row or per-node planner boundary. [R4] [R5] [G2]

The input helper uses `CStr::to_string_lossy`; returned strings replace embedded NUL with the Unicode replacement character. These are concrete text policies, not a generic binary buffer contract. The safe language must distinguish validated UTF-8 text, arbitrary bytes, and NUL-terminated imported text. A raw CBOR block cannot be carried through this string path without a codec. [R5]

There are also intentional surface-specific codecs. FFI update events use standard padded base64 for block bytes while HTTP events use hex. Reusing a serializer because both surfaces represent “the same event” can break clients. The codec is an explicit boundary obligation. [R15]

For ordinary in-process planner data, use borrowed read-only spans and explicit scalar/tag layout. For canonical database bytes, use the database codec with its documented ordering and numeric rules. For browser/JS messages, use the host adapter's JS conversion. A C ABI layout is target-specific and must not accidentally become the persistent wire format.

## First planner component: a concrete small interop design

**Proposed stage A:** port deterministic candidate ranking from `select_best_index_with_estimates`, then expand to candidate eligibility and access-path construction. At the ranking seam, Rust can supply an immutable ordered array of candidate descriptors, each containing the normalized shape score and optional capped entry count; Vive returns the winning ordinal. Rust retains the source index descriptions and constructs the original scan nodes. This isolates the interop mechanism while exercising iteration, tagged optional values, bounded numeric domains, deterministic ties and a real production decision. It is only an integration smoke test; the first meaningful planner milestone must also own candidate eligibility, typed-value conversion, bounds, residual predicates and ordering decisions. Ranking alone is not that milestone. [R16]

Observed ranking behavior is exact: an index-count winner is used only when **all usable candidates** have counts; smaller count wins, then larger shape score; otherwise the largest shape score wins. Strict comparisons retain the first candidate on a complete tie. A valid port must not independently rank partial estimates, reorder candidates, or replace “unavailable estimate” with zero. [R16]

Illustrative C surface (a proposal, not implemented Vive syntax or a finalized schema):

```c
struct vive_candidate {
    uint32_t shape_score;
    uint32_t has_count;      /* imported as a checked 0/1 domain */
    uint64_t capped_count;
};

struct vive_choice {
    uint32_t found;          /* 0/1; ordinal is used only when found */
    size_t ordinal;
};

uint32_t vive_choose_index(
    const struct vive_candidate *candidates,
    size_t candidate_count,
    struct vive_choice *out);
```

The wrapper must derive and test C size, alignment, field offsets, calling convention and target-width transport from one interface definition. It must not assume a 64-bit `size_t` on every target. A numeric range such as `has_count ∈ {0,1}` is semantic; its chosen ABI layout is a separate constraint. No dynamic schema negotiation or general versioning service is needed for the first build-linked component: pin the generated header, library and adapter together in the build.

Ownership rule: Rust borrows the immutable candidate slice until the function returns, gives exclusive access to `out`, and then resumes ownership. The Vive function retains no pointer, spawns no task, calls no host callback and allocates no global runtime. Returning an ordinal rather than a pointer or borrowed language object keeps the result independently ownable. Empty input returns `found=0`; ties and missing estimates follow the Rust rule. Nonzero status is an integration/representation failure, not a substituted database query error.

This tiny first slice does not by itself make the database faster or smaller. It validates the ABI, toolchain, library-linking path and source-level proof obligations. The next stage should move eligibility, condition analysis and full scan selection across the same boundary, using flat arrays plus offset-indexed request-local data or an owned output arena. The Rust wrapper should materialize owned plan objects before releasing any input arena. Do not call across the boundary once per row or once per AST visitor operation.

**Proposed stage B:** move immutable plan construction, while keeping concrete Rust plan-node instances and execution in Rust. The current `Planner` contains fetcher, Lens, ACP, read-validator, query-limit and estimate state; a new declarative planning input must make those dependencies explicit. Existing `PlanResult` additionally carries ordering-only fields, aggregate render keys, warnings and index information. A port that returns just the apparent node tree silently loses behavior. [R2]

**Proposed stage C, later:** port streaming operators. This is when a stable host abstraction for `init → start → next* → close`, borrowed row validity, pending wakeup, cancellation and asynchronous close becomes necessary. `PlanNode::value()` is only valid after successful `next`, and mutation of the node can invalidate the row. Model a row loan that ends before the next mutable poll, or copy into an owned batch. Never export a raw Rust `Future` or trait-object vtable. [R3]

## Portability lessons from real deployment paths

| Target/path | Source evidence | What can be claimed from this audit |
|---|---|---|
| Native Linux/macOS | Release workflow has full and lean FFI variants for x86-64/ARM64; full includes native, Wasmtime, Vera, libp2p; lean omits Wasmtime/Vera. [R17] | Configured builds and capability differences; no fresh successful build or runtime result. |
| iOS | Workflow builds device and simulator XCFrameworks; iroh variant has `iroh,native,vera,libp2p`, lean has `native,libp2p`; build script defaults iOS 15 and emits module/Swift package. [R18] | Concrete packaging design. Not proof that a Vive artifact already links/runs on iOS. |
| Browser Wasm | Uses JS serialization, page-owned single worker and OPFS; client close does not own/stop the shared page pool. [R6] [R19] | An actual host-adapter design; broad native thread semantics are inappropriate here. |
| Other hardware / bare metal | No bare-metal execution or general `no_std` database evidence examined; current planner uses owned strings, maps, `Arc` and dynamic service interfaces. [R2] | No microcontroller, arbitrary-OS, or no-allocation portability claim. A freestanding ranking kernel would be a much smaller claim. |

The Apple README still says its default is a Redb build and that it avoids Regolith. Current FFI opens only Regolith/memory, and the script/workflow specify different feature combinations. Treat the README paragraph as stale, not as a runtime constraint to preserve. [R20] [R21] [R18]

Browser state also exposes why resource ownership must be hierarchical: one `DefraClient` can close while other clients continue using the page pool. The pool lifetime belongs to the host/page, not to whichever database first requested it. A language that silently makes every library “own the current runtime” will close unrelated work or leak one runtime per client. [R19]

Rust's `PlanNode` uses `async_trait(?Send)` on wasm and normal `async_trait` natively. This is evidence for separating local tasks from transferable work, not erasing the difference so all code appears portable. A source-level pure planner can be portable without a shared-memory atomics runtime; an async network library must declare and satisfy its target's host capabilities. [R3] [R7]

## Required language and toolchain capabilities, prioritized

| Priority | Capability | DefraDB reason |
|---|---|---|
| First interop slice | Explicit C record/tag/scalar layout, imported/exported functions, stable generated declarations | Both directions must agree on ABI; current Go and Rust headers demonstrably differ. |
| First interop slice | Borrowed immutable spans, exclusive output loan, no escape | Candidate data can be passed once without allocating/copying each object. |
| First interop slice | Semantic numeric domains distinct from physical representation | Ordinals, counts, score, booleans and byte offsets have different meaning and target-width needs. |
| First interop slice | Closed sums/options and complete matching | Missing estimate differs from zero; no candidate differs from index zero. |
| First interop slice | Deterministic iteration/ties and cross-profile arithmetic | Index selection and cursor consistency can change if representations or optimization alter decisions. |
| Before streaming | Library-defined resource states and row-loan validity | `PlanNode` has an async lifecycle; a borrowed current row cannot outlive its mutable cursor step. |
| Before asynchronous FFI | Completion obligations, retained capture ownership, inline callback contract | `Reply` must respond once; foreign strings and contexts need different lifetimes. |
| Before scheduler port | Local-task affinity distinct from `Send`/transferability; may-block effects | Worker-local futures and callback reentry have different rules from plain caller threads. |
| Before full embedding | Fallible terminal outcomes and host-owned service scope | Commit, database close and page runtime shutdown cannot be replaced with object drop. |
| Throughout | ABI/codec manifests and end-to-end retained artifact accounting | Adding a C shim does not remove the Rust engine, allocator, network, Wasmtime, or target libraries. |

Vive already has useful modeled foundations: ownership/custody, resource completion, scoped views and native C emission. Its own design explicitly says arbitrary foreign pointer provenance and general C-rendering correctness remain assumptions/validation work. The numeric frontend's current `bl_fn_` scalar ABI is an internal fixture, and the successful counter fixture crossed only i64 values. Neither establishes typed spans, a general Rust importer, or a complete DefraDB plugin ABI. [V1] [V2]

## Acceptance gates for the proposed interop path

1. **Generated-layout agreement:** compile the same interface with Rust `#[repr(C)]` and Vive/C on each selected ABI. Check actual alignment, offsets, integer transport and symbol signatures. Test behavior through calls in both directions. This is a boundary test, not source-text comparison.
2. **Ranking equivalence:** same candidates, original order, missing estimates, all counts, cap ties, shape ties, empty set and 64-bit count boundaries. Differentially compare the existing Rust function and Vive result before substituting it.
3. **Ownership:** Rust can drop temporary input immediately after the call; repeated calls with reused arenas remain correct; returned ordinals never address retired storage. Under memory tooling, exercise empty and zero-length spans plus a malformed tag or null/nonzero-length combination rejected at the wrapper boundary.
4. **Complete-query equivalence:** after substitution compare result data, ordering, errors, warnings, EXPLAIN/index-fetch behavior, transaction semantics and authorization, with the source-pinned independent Go corpus. Ranking equivalence alone is not the full acceptance gate.
5. **Thread/runtime neutrality:** the pure call works on a foreign caller and a worker, never blocks/reenters/spawns, and creates no runtime. For later async APIs, separately reproduce inline failure, delayed success, cancellation, shutdown, duplicate completion and reentrant callback cases.
6. **Portable artifact gate:** native x86-64/ARM64 first, then Wasm and an Apple link/run fixture. Count the Rust host plus Vive object/shim, allocator/runtime dependencies and required codec metadata. Compare end-to-end planning time as well as pure kernel time; count conversion and boundary overhead.

The current Rust repository already contains meaningful tests for single-worker deadlock avoidance, sync reentry rejection, callback completion after panic/shutdown and async reentry, plus invalid/stale handles. These are reusable scenarios for future Vive adapters, not tests run by this audit. [R22] [R23]

## Decisions this evidence supports

- Choose a C ABI for early Rust reuse; keep Rust-native ABI interoperability out of the language's first mandatory implementation.
- Make borrow duration, transfer, callback completion and execution affinity visible in interface contracts. Do not equate every `Send` factory with a movable future.
- Keep pure planning, asynchronous execution and persistent storage separate so portability can progress without replacing the whole database runtime.
- Prefer a generated, coarse, typed interface over JSON at an inner hot boundary, but retain existing public JSON codecs unchanged.
- Do not use panic-abort size gains for a host-embedded artifact whose current failure contract catches internal panics; the FFI release deliberately retains unwinding for containment. [R24]
- Delay new scheduler implementation until an actual ported operator requires it. Today's narrow planner need is compatible with running entirely inside the existing Rust worker.

## Source references

[R1]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/defra-version/src/lib.rs#L3-L26
[R2]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/builder/mod.rs#L41-L98
[R3]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/traits.rs#L16-L56
[R4]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/ffi/src/query/exec.rs#L16-L215
[R5]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/ffi/src/types.rs#L6-L327
[R6]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/wasm/src/client.rs#L54-L126
[R7]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/edge/src/lib.rs#L1-L24
[R8]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/ffi/src/runtime.rs#L1-L50
[R9]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/tools/ffi-test/src/builder.rs#L49-L90
[R10]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/ffi/src/call/reply.rs#L5-L57
[R11]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/ffi/src/call/mod.rs#L1-L102
[R12]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/ffi/src/state/registry.rs#L12-L68
[R13]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/ffi/src/node.rs#L273-L320
[R14]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/ffi/src/txn/lifecycle.rs#L47-L112
[R15]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/ffi/src/subscription/create.rs#L95-L112
[R16]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/planner/index_selection/conditions.rs#L334-L380
[R17]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/.github/workflows/release.yml#L154-L208
[R18]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/.github/workflows/release.yml#L312-L356
[R19]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/wasm/src/client.rs#L437-L474
[R20]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/tools/apple/README.md#L24-L29
[R21]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/ffi/src/node.rs#L82-L124
[R22]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/ffi/src/call/tests.rs#L71-L193
[R23]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/ffi/src/negative_tests.rs#L128-L190
[R24]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/ffi/src/lib.rs#L124-L147
[R26]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/ffi/src/subscription/manage.rs#L10-L179
[R27]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/ffi/src/query/exec.rs#L305-L372
[R28]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/edge/src/task.rs#L16-L154
[G4]: https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/cbindings/cutils.go#L37-L43
[G5]: https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/cbindings/cutils.go#L247-L256
[G1]: https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/cbindings/libdefradb.h#L68-L94
[G2]: https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/cbindings/query_execute.go#L27-L82
[G3]: https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/cbindings/defra_structs.h#L6-L90
[V1]: https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/core/DESIGN.md?plain=1#L89
[V2]: https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/docs/vive/15-defra-baselines.md?plain=1#L169
[E1]: https://doc.rust-lang.org/reference/type-layout.html
[E2]: https://doc.rust-lang.org/reference/items/external-blocks.html
