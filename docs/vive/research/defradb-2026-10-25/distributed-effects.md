# DefraDB distributed effects and application boundaries

Research snapshot: 25 October 2026. This memo inspects Go commit a19570c8200a4e4d98fb572183157e828379cb98, Rust commit 76e33a06a85d4e5108a59f2aac92070df70e51de, and local Vive commit 24c01c056e8c6a5c406d775234351200fd46a930. It is a source audit and design proposal. No integration tests, restart tests, or performance benchmarks were run for this memo.

## Main conclusions

1. Vive needs to distinguish local ownership from durable responsibility. A receiver that acknowledges a replicated head takes responsibility for eventual merge or a durable terminal rejection, even if its current task is cancelled and its process restarts. Ordinary RAII, a scoped task tree, and a type named Future do not establish that property.
2. Request authority must be explicit immutable data carried across calls and worker boundaries. It must not be a thread-local identity, global DID-to-token map, or unrestricted parameter on arbitrary functions. Identity, authorization, signing authority and data-encryption configuration are related but distinct.
3. Retrying a transaction is safe only under an effect restriction. Remote ACP checks, KMS material, embeddings, signatures, randomness and identity allocation must be prepared or accounted for so a retry does not become a different logical operation.
4. Stream semantics belong in an explicit API contract: ordered revisions, possibly lossy notifications, coalesced current-state invalidations and durable replay cursors are different things. DefraDB currently contains observable differences between the Go and Rust event paths under overload.
5. The right first port remains an in-process pure planner. Keep the host's network, durable transaction engine, cryptography, authorization providers and Wasm engine behind Rust adapters. Moving these into a new language before its boundary semantics work would expand the trusted implementation surface without isolating a language benefit.
6. These are requirements for a small composable type/resource/effect system and libraries. They do not justify database-specific keywords, a baked-in actor framework, a built-in CRDT store, or a mandatory network runtime.

## 1. Where the application boundaries actually are

Go's request path parses GraphQL, detects subscriptions, installs a warning accumulator, constructs a planner with the request identity and explicit DB/ACP/P2P/Lens dependencies, and executes it. These dependencies are passed as values; they are not all one abstract query operation. See [Go internal/db/request.go:23-80][G-request]. Go's transport implementation is partly outside this repository: node assembly imports github.com/sourcenetwork/go-p2p and supplies a blockstore; go.mod pins go-p2p v0.1.14 and Lens host-go v0.11.0. The local source therefore establishes the composition seam but not the whole Go transport implementation. See [Go node/node_p2p.go:13-51][G-p2p] and [Go go.mod:34-56][G-mod].

Rust exposes a sharper separation:

- Ingress authenticates a request and creates RequestContext.
- The query/DB layer creates an attempt, consuming pre-resolved inputs.
- The storage engine commits; ordered commit callbacks publish the committed result.
- P2P delivery runs separately and writes durable delivery markers.
- Incoming replication checks authority, stores/adopts the root, durably registers responsibility, then replies.
- A receiver-owned retry process fetches and merges missing data later.
- Wasm migrations execute through a separate engine with its own resource limits.

A language design should preserve these seams instead of collapsing them into one ambient async context. In particular, query planning, transaction isolation, authorization and reliable transport are four different protocols.

## 2. Authority is a value, but a value is not automatically a grant

### Observed request handling

Rust's RequestContext is a cheap cloned immutable value behind Arc. It carries an acting identity, DAC-bypass result, encryption/signing settings, batch session, creator and request bearer. Its production implementation deliberately carries no request state in thread locals, task locals or process globals. Its test-only ambient feature must not be mistaken for the production mechanism. See [Rust defra-core/request_context.rs:1-61][R-context].

HTTP middleware parses the identity once and puts the resulting context into request extensions. It specifically avoids publishing request bearer tokens into a process-wide DID map: two concurrent requests from the same DID can carry different authorization tokens. See [Rust http/auth_middleware.rs:49-100][R-auth]. Context lookup returns the token only for its presenter; an explicitly tokenless request remains distinct from the absence of a request bearer context. See [Rust defra-core/request_context.rs:198-224][R-bearer].

The live GraphQL subscription captures the subscriber's bearer, preserves signing configuration, and recomputes DAC bypass for each event before re-executing the scoped query. This is concrete evidence that a subscription's authentication cannot be treated as an immutable forever-valid authorization verdict. See [Rust http/handlers/graphql/query.rs:370-434][R-sse].

Go's document access rules also refute simplistic assumptions such as "anonymous means denied." They permit public/unregistered documents and wildcard actor grants and distinguish explicit grants from generally public access. Historical commits require their own document/collection access checks; filtering current documents alone does not protect commit history. See [Go internal/db/acp/check.go:119-175][G-acp] and [Go internal/planner/commit.go:295-369][G-commits].

### Language implications

Use finite effects such as storage read, storage write, network, clock and randomness to describe what an operation can do. Use ordinary opaque values to describe who may do it and on what object. A generic net effect does not confer authority to fetch a private document. Conversely, encoding every runtime DID or CID into a compile-time effect row would cause needless type and specialization growth.

The foreign adapter should construct a sealed request authority/context value. Planner inputs should contain policy requirements and opaque policy IDs, not raw tokens or private signing keys. The Rust executor can resolve the policy when it executes the resulting plan. That keeps a pure planner usable without network or secret-handling effects.

Keep at least these concepts separate at the API boundary:

| Value or obligation | What it establishes | What it does not establish |
| --- | --- | --- |
| Authenticated identity | Who presented a valid credential | Permission to read every object |
| Request bearer | Credential presented for this logical request | Authority for another request with the same DID |
| Read permission decision | Access under a particular policy/provider state | Permanent access for a live subscription |
| Signing capability | Permission to request signatures from a signer | Document read access |
| Rooted read capability | Authority for reachable allowed blocks under one root | Authority for every block named in the request |

The type system can prevent fabrication and accidental mixing. Revocation, expiry and a truthful foreign provider remain runtime/library responsibilities.

## 3. Transaction retries require replayable effects

Rust represents an external input by its complete request bytes and a finite input kind. Kinds include embeddings, KMS keys, signatures, encryption, ACP decisions, write/read validation and allocation. One logical request has an exact-request memo whose first answer wins. It is shared between attempts, not indiscriminately between independent requests. This preserves drawn keys, nonces and ciphertext across retries. See [Rust query/prepared.rs:64-138][R-prepared].

A transaction-scoped mutator does not fetch remote inputs inside its transaction. A miss returns NeedsInput; the caller rolls the statement back to its savepoint, resolves the input, records it and tries the statement again. It preserves the first short ID drawn for a create. See [Rust db/write/doc.rs:35-58][R-mutator]. The HTTP loop executes the request, notices its internal retry-input value, resolves it and retries with updated prepared mutations. See [Rust http/query_context.rs:48-79][R-input-loop]. The source records that suspended external-input waits hold no transaction [Rust query/prepared.rs:13-25][R-wait].

There is a subtle distinction in ACP: transaction-capable providers remain live so their reads participate in conflict validation; external providers use prepared responses. The request key incorporates identity, permission, policy, resource, document and bearer. A memo that keyed only by document ID would cross authority boundaries. See [Rust query/txn/context.rs:177-233][R-acp-memo].

### Language implications

Do not make automatic retry a property of arbitrary async functions. A retryable transaction body should expose only replayable operations or staged input requests. External effects belong outside that body, with explicit re-entry and validated dependencies. The language can enforce a restricted effect boundary; the DB library owns isolation and retry policy.

A useful conceptual interface is:

    attempt(context, snapshot, prepared_inputs)
        -> Completed(writes, result)
         | NeedsInputs(requests, continuation_inputs)
         | Failed(error)

This is a proposed interface shape, not an existing Vive API or executable snippet. A miss must preserve progress and not run the irreversible operation twice. The contract must also define how changed dependencies invalidate prepared values; keeping an old authorization decision forever would be unsafe.

Ordinary typed results are enough for the control protocol. There is no need for a mandatory algebraic-effect runtime or continuation capture implementation. The compiler can lower these alternatives to standard control flow; the reusable library can provide the request loop.

## 4. Acknowledgment transfers durable responsibility

Rust's incoming PushLog handler checks collection access before processing and constructs the reply only from processing's result. The successful reply means the head is merged or receiver-owned; capacity failures map to protocol-specific negative replies. See [Rust p2p/sync/coordinator/event_handler/pushlog.rs:13-42,85-114,153-201][R-push-reply].

The processing path registers every unmerged acknowledged head, even a DAG complete on arrival, with the receiver's durable retry clock. Existing registrations retain their original recovery provider rather than letting a replay overwrite authority or reset backoff. Capacity is a refusal, not a dropped-success state. Registration and scope retirement take place in one storage-engine transaction before acknowledgment. See [Rust p2p/sync/manager/process/pushlog.rs:395-625][R-push-process].

The durable pending-store model makes the asymmetry explicit: push-originated registrations must survive restart because success destroys the remote sender's retry record; pull-originated requests need not be persisted the same way because the caller can issue the pull again. A durable obligation is retired after merge or durable quarantine, not after queue submission, TTL eviction or emission of a readiness event. See [Rust p2p/sync/pending_store/mod.rs:1-25][R-pending].

The local outgoing path is also a protocol. A commit callback publishes in commit-receipt order and submits the P2P broadcast. A separate completion token allows the commit to wait for the broadcast's durable marker handling. Its Drop signals handling completion, which includes an explicit give-up case, not proof of successful delivery to a peer. See [Rust db/event/emission.rs:30-62,105-137][R-emission].

### Language implications

A single owned handle is insufficient to express all of this. Model separate states such as unaccepted request, accepted durable obligation, merged receipt and durable rejection. Reply construction should consume an appropriate receipt or durable-responsibility token supplied by the host. A queue send alone must not produce a success receipt.

Do not serialize a live pointer or in-memory task as the durable token. Persistence should store a library-defined value such as a root CID, scope, recovery provider and verified replay authority. A restore operation validates that value and re-establishes the live owner.

The current Vive core already models lost acknowledgments and authoritative reconciliation, but its theorem is conditional on primitive laws and its abstract world. DefraDB is a concrete acceptance case for implementing those laws. The C/FFI adapter and storage engine must truthfully report persistence and settlement; the language checker cannot infer fsync or remote delivery from a function name. See [Vive core/DESIGN.md:13-29,49-59,107-113][V-core].

## 5. Streams reveal a real Go/Rust behavioral difference

The Go channel bus processes subscribe, unsubscribe, publish and close commands on one channel to preserve order. Publishing sends into that channel; delivery sends into every subscriber channel and can block on a slow consumer. This remains true despite the local Publish comment calling it non-blocking. See [Go event/channel_bus.go:46-87,125-178][G-bus].

Rust's raw ChannelBus has bounded per-subscriber buffers and uses try_send. On full buffers it increments a dropped counter and discards the message. The Subscription exposes that counter. Its separate document-change observer coalesces repeated document IDs and switches to an explicit full-scope resync flag when distinct-document capacity is exceeded. See [Rust events/channel_bus.rs:260-302][R-bus], [Rust events/subscription.rs:109-123][R-drop] and [Rust events/document_changes.rs:20-28,51-86,102-105][R-changes].

The FFI raw subscription poll returns the dropped count with an event or no-event result [Rust ffi/subscription/manage.rs:35-69][R-ffi-poll]. The inspected HTTP GraphQL SSE loop receives raw messages without checking the dropped counter [Rust http/handlers/graphql/query.rs:395-445][R-sse]. This is an observed potential gap under overload, not a reproduced data-loss test. It should enter the parity acceptance corpus rather than be silently treated as equivalent semantics. The generic Bus comment about raw subscribers retaining events is less precise than the actual bounded implementation.

### Language implications

Provide explicit stream contracts or distinct library types for:

- Ordered event delivery with backpressure.
- Bounded notifications with a reported gap or dropped count.
- Coalesced invalidations that require rereading current state.
- Durable event cursors with replay after disconnect.

Use a tagged receive result to distinguish event, gap/resync, closed and cancelled where applicable. An Option value alone cannot express all these outcomes. Keep capacity and overflow policy inspectable. A language's automatic task cleanup should close registrations, but it cannot invent missed revisions after a lossy queue.

Do not claim that every observer should be lossless. The current-state observer demonstrates a cheaper lawful behavior: coalescing is useful when the observable contract asks for the latest state rather than each transition.

## 6. Bounded graph work must preserve continuation state

The current Rust head includes a rooted authorization walker. It authorizes a requested CID only after the walk reaches it. It limits a pass to two seconds and 200,000 attempted nodes, yields periodically even for in-memory reads, and returns a retryable timeout rather than a partial authorization success. When cancellation interrupts a read, the in-flight CID is restored to the frontier. A seen set alone is insufficient: marking a node seen and losing the read would make later passes skip it forever. Encryption links are excluded from authority propagation. See [Rust p2p/sync/car_authorization.rs:22-43,73-169][R-walk].

The registry single-flights identical walks and retains incomplete state with bounded CID and slot budgets. Its RAII guard saves resumable progress and wakes duplicate waiters even on cancellation. See [Rust p2p/sync/car_authorization_registry.rs:146-207,237-300][R-walk-state].

The serving path re-derives authority after restart from durable policy and root metadata. It states that replication filters choose announced roots and are not a block-read security boundary. It avoids reading a huge denied payload merely to decide access; indexed metadata suffices for that case. See [Rust p2p/sync/coordinator/event_handler/car.rs:254-303,354-429][R-car].

This is an excellent later Vive acceptance workload: ordinary records/sums, an explicit resumable work queue, bounded borrowing, cancellation-safe state transitions and a few trusted async host operations. It tests deeper resource semantics than a toy socket, without requiring Vive to replace libp2p. The quotas, graph traversal algorithm and authorization rules remain application libraries.

## 7. Wasm migration is a host capability, not a second mandatory language runtime

Rust Lens runs one document at a time on the caller's task. Its Wasmtime backend is optional; a build without it returns RuntimeUnavailable when registering or invoking migrations rather than silently treating migration as identity. See [Rust lens/pipeline.rs:3-4,75-105][R-lens-pipeline] and [Rust lens/engine/unsupported.rs:13-43][R-lens-off].

The sandbox supports memory, fuel and epoch limits. Fuel and ticks reset per input document, so a long legitimate stream is distinct from one document that does not progress. Concurrent run-to-completion calls take permits; streaming calls intentionally do not retain a permit while waiting on a source that may itself need a Lens call. The reason is a concrete nested-call deadlock. See [Rust lens/engine/sandbox.rs:14-51][R-lens-limits]. Pipeline permits are acquired together, avoiding partial permit acquisition and waiting for the rest [Rust lens/engine/shared.rs:114-125][R-lens-permits].

Vive should compile library code to a portable representation and expose host imports as capabilities, reusing Wasmtime or another host where needed. Fuel, allocator policy and cooperative yields need observable contracts at the host boundary. An opt-in plugin runtime can be absent from pure planner builds; it is not an inherent deployment dependency of every Vive binary.

## 8. Desired state and observed state are different outcomes

The collection-subscription manager commits the desired set first, then installs or removes live transport topics. Concurrent opposite changes and transport failures go to a per-topic reconciler. A subscribe call can return a transport error after the desired subscription is already durable; a later retry is not starting from nothing. The source explicitly describes the race where unsubscribe commits, subscribe commits, the old unsubscribe then removes the live topic, and reconciliation must reinstall it. See [Rust p2p/sync/coordinator/subscriptions/mod.rs:1-19,121-166][R-reconcile].

Vive should not force every effectful operation into success-or-no-effect failure. Useful alternatives include DesiredCommitted/LiveApplied/PendingReconciliation/Rejected/Unknown, selected by the library's actual contract. Normal Result can carry such values, so this does not require a new language primitive. The core requirement is correlated sum ownership: each outcome preserves the exact state and owner needed for recovery. Calling an operation twice blindly after an error is not equivalent to resuming the declared pending outcome.

This is distinct from durable data replication: a desired configuration record authorizes future work, while a document delivery registration owes completion of already accepted work. Both need responsible owners, but their discharge conditions differ.

## 9. Minimal language surface versus libraries

| Needed for the acceptance workload | Core language responsibility | Library/host responsibility |
| --- | --- | --- |
| Immutable request context | Records, opaque types, safe sharing, explicit argument/capture | Credential verification, expiry, policy evaluation |
| Transaction replay | Sum types and finite effect restrictions | Isolation, input memo, savepoints, dependency validation |
| Durable acknowledgment | Resource/typestate interfaces with explicit transfer | Journal format, atomic persistence, retry/quarantine |
| Cancellation-safe walker | Ownership of state across suspension; exhaustive exits | Work quotas, fairness policy, graph algorithm |
| Subscription contracts | Typed outcomes, ownership and closure | Overflow, coalescing, durable replay storage |
| Wasm Lens | Stable typed imports/exports, target adapter contracts | Wasmtime, fuel/epoch engine, plugin policy |
| Rust interop | Explicit layout, borrowed-span lifetime, callback and unwind rules | Translation to Rust executors, storage, P2P and crypto |
| Observability | Stable error alternatives and optional metadata | Logs, counters, traces and wire error mapping |

An effect such as net or clock is descriptive authority at the interface; it does not prove liveness, bounded latency or exactly-once effects. A type-level state name should correspond to a justified host operation. Otherwise typestate merely gives misleading names to unchecked assertions.

## 10. Proposed migration and acceptance sequence

1. First implement a pure planner slice over explicit schema/index/query data. Rust retains authority, storage and execution. The planner may describe required permission filters but cannot remove or resolve them from unaudited tokens.
2. Add cancellation-aware pull execution for pure operations over borrowed row batches. The host owns stream, snapshot and memory lifetimes. Exercise gap/closed/cancelled outcomes separately.
3. Port a resumable bounded graph algorithm, such as rooted reachability, behind trusted Rust block-read and authority adapters. Force cancellation between dequeue, read and commit of visited state.
4. Port an effect-limited transaction transform with prepared inputs. Reproduce a changing embedding source field, same-DID/different-token requests, random nonce reuse across one logical retry, and savepoint rollback.
5. Only then port durable delivery state-machine logic. Inject crash boundaries immediately before/after registration and reply. Verify that every success-acknowledged root becomes merged or durably quarantined after restart.
6. Leave network transports, external auth providers, cryptographic primitives and plugin engines in Rust until a separate benefit and acceptance matrix justify replacing them.

These steps should produce executable counterexamples, not only new language prose. For each gate report actual artifact identity, exact supported operation set and which external laws remain trusted.

## Focused regression cases

- Two interleaved requests have the same DID but distinct bearer tokens; neither may observe the other's credential.
- A subscriber loses DAC-bypass permission between events; later data respects the new verdict.
- An anonymous wildcard grant and a public document still work; rejecting all anonymous requests is not a valid security shortcut.
- A historical commit shared by several documents is visible only under the allowed owner scopes.
- A transaction misses a remote input; external fetch occurs without the transaction and its retry uses the same logical input identity.
- A full pending registry returns capacity failure; the sender retains retry responsibility.
- A process dies after a success reply; the receiver replays its durable root registration.
- An identical root is replayed by another peer; the original provider and authority are not silently replaced.
- A slow raw subscriber overflows; an explicit gap is observable according to the chosen contract.
- A coalesced current-state observer overflows distinct document capacity; it requests a full resync.
- Cancellation interrupts a block read after dequeue; resuming reaches the same node rather than losing it.
- A Lens pipeline requests nested work while permits are exhausted; the contract prevents the hold-and-wait cycle.
- A build without the Lens engine rejects migration explicitly rather than pretending it succeeded.

## Evidence links

[G-request]: https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/db/request.go#L23-L80
[G-p2p]: https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/node/node_p2p.go#L13-L51
[G-mod]: https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/go.mod#L34-L56
[G-acp]: https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/db/acp/check.go#L119-L175
[G-commits]: https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/planner/commit.go#L295-L369
[G-bus]: https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/event/channel_bus.go#L46-L178
[R-context]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/defra-core/src/request_context.rs#L1-L61
[R-bearer]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/defra-core/src/request_context.rs#L198-L224
[R-auth]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/http/src/auth_middleware.rs#L49-L100
[R-sse]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/http/src/handlers/graphql/query.rs#L370-L445
[R-prepared]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/prepared.rs#L64-L138
[R-mutator]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/write/doc.rs#L35-L58
[R-input-loop]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/http/src/query_context.rs#L48-L79
[R-wait]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/prepared.rs#L13-L25
[R-acp-memo]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/txn/context.rs#L177-L233
[R-push-reply]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/p2p/src/sync/coordinator/event_handler/pushlog.rs#L13-L201
[R-push-process]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/p2p/src/sync/manager/process/pushlog.rs#L395-L625
[R-pending]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/p2p/src/sync/pending_store/mod.rs#L1-L25
[R-emission]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/event/emission.rs#L30-L137
[R-bus]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/events/src/channel_bus.rs#L260-L302
[R-drop]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/events/src/subscription.rs#L109-L123
[R-changes]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/events/src/document_changes.rs#L20-L105
[R-ffi-poll]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/ffi/src/subscription/manage.rs#L35-L69
[R-walk]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/p2p/src/sync/car_authorization.rs#L22-L169
[R-walk-state]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/p2p/src/sync/car_authorization_registry.rs#L146-L300
[R-car]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/p2p/src/sync/coordinator/event_handler/car.rs#L254-L429
[R-lens-pipeline]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/lens/src/pipeline.rs#L75-L105
[R-lens-off]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/lens/src/engine/unsupported.rs#L13-L43
[R-lens-limits]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/lens/src/engine/sandbox.rs#L14-L51
[R-lens-permits]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/lens/src/engine/shared.rs#L114-L125
[R-reconcile]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/p2p/src/sync/coordinator/subscriptions/mod.rs#L1-L166
[V-core]: https://github.com/vive-code-lang/vive/blob/24c01c056e8c6a5c406d775234351200fd46a930/core/DESIGN.md?plain=1#L13-L113
