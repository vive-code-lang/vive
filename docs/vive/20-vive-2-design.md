# Vive 2.0: Surface, Core and typed concurrency

Design for review, 26 October 2026. Vive 2.0 combines the practical compiler
architecture developed in CoLang with Vive's checked systems Core. Our target
is to outperform idiomatic Rust and C++ on matched DefraDB workloads while
keeping deployments small. Ordinary typed code should express who owns
storage, which tasks can access it, and who must finish outstanding work.

## Direction and layer boundary

**Surface** owns source syntax, names, local inference, diagnostics and
elaboration. **Core** owns the lower-level language, procedure contracts,
resource transitions, admission and systems lowering. Surface should infer
routine local facts and publish closed contracts at reusable boundaries. A
signature must describe values, accessible storage, escaping dependencies and
the responsibility returned on each outcome.

```mermaid
flowchart LR
    S[Surface source and contracts] --> E[Typed elaboration]
    E --> C[Core procedures and library operations]
    C --> K[Core admission]
    K --> M[Modeled execution]
    K --> N[Native lowering and host adapters]
```

Surface must establish that elaboration preserves its intended behavior. Core
checking then establishes the admitted program's modeled safety. Native
renderers and adapters require their own correspondence evidence. This gives
each team a clear obligation without attributing the whole pipeline to one
checker.

The [Surface plan](../../surface/PLAN.md) calls for an independent
semantic-contract corpus at S1, followed by one runnable connector at S2.
Its [Core interface](../../surface/CORE_INTERFACE.md) specifies how to check
emitted source and what the typed host prototype can accept. The root
numeric-domain prototype and Core frontend are independent implementations.
For `.vive` text, `LowLevel.compile` parses the input and passes the document
to `LowLevel.compileDocument`. A frontend that has resolved procedure and
block numbers can pass a named procedure table to `LowLevel.compileSource`.
Both routes infer block contexts and check the graph.
The standalone `checkExecutable` entry additionally checks that both exits
discharge the executable's owners and granted obligations.
[Current interface](../../core/Vive/LowLevel.lean),
[source guide](../../core/examples/README.md),
[numeric prototype](18-domain-frontend.md).

## Values, outcomes and responsibility

Use independent value facts rather than one overloaded storage classification.
This distinction is central to CoLang's compositional value model.

| Fact | Meaning at a boundary |
| --- | --- |
| Ownership | Permission to copy, move or dispose, including explicit terminal duties. |
| Dependencies and access | Roots that must stay live and the shared-read or exclusive-edit footprint. |
| Validity | Whether liveness suffices or structural mutation can invalidate a witness. |
| Representation | Size, alignment, relocation, pinning and ABI requirements. |
| Mobility | Separate permission to transfer, share and survive suspension. |
| Outcomes and effects | Returned values, owners and outstanding work on every declared result. |

Products preserve their fields' obligations. A sum carries the obligations of
its selected arm. Generic wrappers preserve their arguments' dependencies and
terminal policies. A local task observation can depend on a live scope without
borrowing its memory. An index witness additionally depends on the relevant
storage fact remaining valid.

Vive's [owned-vector library](../../core/std/owned-vector.md) already expresses
one such outcome. On a successful `vector_push<T>`, the vector owns the item.
If growth fails, the caller still owns it. That typed storage subset has its
own checker. Lending one of its elements to a scoped task requires further
compiler work.

The proposed memory baseline uses unique ownership, lexical borrowing and
explicit shared owners. Resource completion has its own rules. Reclaiming a
request object does not establish that an external transaction settled or a
device stopped writing.

These signatures are **proposed interface notation**:

```text
choose_index(view input: PlanningInput, edit scratch: Scratch)
    -> Candidate(IndexId, OrderFacts) | NoCandidate
     | NeedCapacity(required) | PlanningError(code, subject)

submit(take request: Request)
    -> Applied(Receipt) | Refused(Request) | Unknown(Pending)
```

The planning call retains no pointer. Input and scratch remain caller-owned on
every outcome. A candidate records only the facts established by this pass.
Capacity refusal publishes no usable partial decision. Submission refusal
returns the request, while an uncertain acknowledgment returns an owned pending
obligation. Definitive reconciliation requires an authoritative adapter
operation. Core's transaction proof assumes that operation.
[Protocol model](../../core/Vive/ProtocolLibrary.lean).

Numeric domains describe legal values separately from storage layout. The
current numeric prototype uses signed 64-bit transport and intermediate range
guards, while Core words have unsigned 64-bit semantics. Their connector must
preserve arithmetic failures and explicit conversions. Representation inference
and checked, wrapping or approximate policies remain separate decisions.
[Numeric direction](17-first-principles.md).

## Concurrency and cleanup

The D50 connector compiles a private Surface unit with one retained view and
one incoming duty that depends on that view. The checked provider supplies
their physical types and identifies the view the duty depends on. Both ordinary
exits consume the duty and retain the original view. The unit reconstructs a distinct singleton `Result`
payload for each exit even though the provider returns no output slots.
The proposed split completion would return the backing and a late-ack duty on
success, or the original read on refusal. [Surface/Core interface](../../surface/CORE_INTERFACE.md),
[D50 receiver](../../surface/tests/operations/retire/README.md).

A child belongs to a lexical scope or an explicitly owned root. Its captured
storage remains live through completion. Immutable footprints may overlap.
Editable footprints must be disjoint from every conflicting live access. The
parent regains conflicting authority after the child completes and its
permissions return.

```text
exclusive whole slice
        │ checked split
   left edit   right edit
        │       │
       child   child
          join
        │
exclusive whole slice
```

Scope ownership and result observation are separate. CoLang implemented ordinary
collections of scope-dependent task observations, with jobs and results held
outside a spawning helper's stack. Dropping an observation consumes that right
while the scope retains responsibility for its child and unobserved result.
This is a useful Vive integration target. General task-observation collections
are outside the current Core source frontend.

Begin with discardable task results. Linear results need explicit join or
recovery paths accounting for cancellation and unobserved completion. CoLang's
earlier collection design and later successor design have different admission
rules here. Vive should adopt each extension only with its complete terminal
policy.

Cancellation requests a transition. A buffer returns only after completion or
cancel-and-join establishes quiescence. A cleanup task may retain the pending
obligation during recovery. Shared publication separately requires an acquire
that observes the appropriate release. Foreign adapters must report actual
backing identity because distinct pointers need not describe disjoint storage.

Core proves prefix safety under its primitive laws. A diverging task may retain
an owner indefinitely. Progress, eventual release and deadlock freedom require
additional arguments. The finite channel-network progress checker supplies one
such bounded result. [Core guarantees](../../core/DESIGN.md),
[progress checker](../../core/Vive/Deadlock.lean).

## Implemented scoped slice traversal

`Vive.ScopedTraversal` provides a reusable checked Core API for mutable traversal.
`check .write` produces a `Plan` and read-only admission is rejected. Its proofs
connect chunk splitting and element indexing to `Vive.Memory` loans. Children
receive disjoint subspans. Each callback receives the original logical index
and a single-cell write loan. With positive chunk width, completed modeled
traversals visit every input index exactly once under every child interleaving
and serial fallback. Events through distinct element loans cannot race.
[Checked traversal](../../core/Vive/ScopedTraversal.lean).

`Plan.emitRust` emits a scoped Rust function with this host signature.

```rust
pub fn for_each_parallel<T: Send>(
    slots: &mut [T], work: impl Fn(usize, &mut T) + Sync
)
```

It uses `split_at_mut`, scoped spawning and joins. Small inputs run serially.
If spawning is refused before either child runs, it regains the whole slice
and visits it serially. Rust checks callback lifetimes, `Send` and `Sync`.
Exact visitation concerns normal completion. A callback may also update shared
state through synchronized host operations. The proof covers accesses through
the supplied element reference. Agreement between this model and the generated
program is tested at the Rust boundary. Panic handling, the renderer, the Rust
compiler and scoped threads are part of that boundary.
[Rust emitter](../../core/Vive/ScopedTraversalRust.lean).

This API is callable from Core Lean and its Rust emitter is a host adapter.
The ordinary `.vive` parser does not yet expose this traversal. Surface should
lower a mutable-slice traversal into an admitted plan plus a callback contract,
then choose the appropriate backend. That connector remains joint work.

For a runnable source-level witness of the underlying range discipline, use
[split-view.vive](../../core/examples/split-view.vive):

```sh
# From core/, with its pinned Lean toolchain
lake exe vive check-exe examples/split-view.vive
lake exe vive run examples/split-view.vive
```

The example writes disjoint cells, returns 11 and releases its owner. Its finite
view tree has a proved serial C lowering. Dynamic scoped traversal uses the
separate API above. Ordinary native forks also elide immediately returning
children. An active sibling still runs when the idle sibling returns an error,
and the combined outcome is preserved. This removes unnecessary threads for
that known case without changing the source concurrency rule.
[View lowering](../../core/Vive/NativeViews.lean),
[fork lowering](../../core/Vive/Values/Native/WorkerBody.lean).

## Lowering and performance policy

Surface emits resolved procedures, explicit outcome edges, argument/frame
partitions, library requirements and source mappings. Core validates calls,
backedges, forks and returns. Libraries supply their operation models and the
preservation, interference and partition laws required by Core. Native adapters
supply layout, backing identity, borrowing duration, cleanup order, memory
ordering and host failure behavior.

A required ownership fact affects admission. An optional range proof permits
check removal. Missing optimization evidence retains the check. Budget
exhaustion must preserve source meaning and declared arithmetic failures.
Public summaries contain every fact an imported caller uses.

CoLang's compiler supplies concrete precedents: dense typed IR, explicit
checked-index evidence, replayed lowering records, local development passes
and bounded release partitions. These preserve useful facts before LLVM
lowering. `noalias`, alignment and arithmetic flags require valid premises
about exact subjects. A shared view alone cannot justify `readonly` for
interior-mutable or foreign storage.

Static scope brands and ownership facts should disappear from runtime code.
Scheduling, allocation, synchronization and observable cleanup still cost work.
Share generic bodies when residual behavior, layout, effects, cleanup and
selected implementations agree. Specialize within measured budgets, including
dictionaries, entry stubs and relocations in size accounting.

Measure ordinary agent-written Vive against idiomatic safe Rust and C++ using
the same algorithms, failures and outputs. Keep tuned controls separately.
Report useful runtime, allocation, memory, retained deployment size and compiler
latency. Inspect IR and assembly to explain results. Distinguish direct host
access from prepared inputs, packing and FFI. Historical table-walk and ordering
results show workload-dependent gaps that further lowering must earn back.
[Table walk](../../core/bench/ordinary/RESULTS.md),
[ordering experiments](../../core/bench/defradb-ordering/INTEROP.md).

## DefraDB acceptance and joint handoff

The baseline study uses Rust DefraDB
`76e33a06a85d4e5108a59f2aac92070df70e51de`. Preserve its selected policy before
changing algorithms. Keep parsing, snapshots, storage, authorization and async
I/O in the host while introducing useful components. The phases below describe
the initial acceptance plan.

| Phase | Component and acceptance |
| --- | --- |
| First slices | Plain-index ordering plus the scoped traversal used by `crates/db/src/index/vector/quantize/kmeans.rs`. Preserve ordering outcomes and complete K-means assignment behavior, including global callback indices and spawn refusal. Keep integration results in each benchmark README. |
| Index decision | Move recursive conditions, eligibility, scoring and order facts. Compare direct Rust, adapter Rust and adapter Vive. The adapter exposes data rather than precomputing policy. Preserve ties, errors and fallback through real planner calls. |
| Probe controller | Pure `begin/step` policy with host-owned cursors and asynchronous probes. Match probe order, caps and observations. Keep snapshot association and recoverable capacity refusal explicit. |
| Scan construction | Move normalization, bounds and residual requirements. Check candidate completeness, identity, multiplicity, specified order, cursor continuation and visible-row limits. |
| Resource-bearing execution | Add pull operators, callbacks and transaction/worker handoffs. Account for partial initialization, uncertain commit, cancellation and shutdown on every outcome. |
| Product deployment | Select feature-equivalent full/lean bundles. Require independent compatibility, persistence/recovery and mixed-node tests before matched throughput, startup, RSS and deployment-size conclusions. |

The direct ordering pilot passes the original Rust host views through
`nativeRust export`. Its entry, `Vive.RustHost.compile` (originally
`HostLeaf.compile`), invokes `Frontend.elaborate` with read-only host
rules and renders safe Rust. Rust type checking and integration tests validate
this route. A preservation proof for those host operations remains open.
The ordinary `LowLevel.compileSource` entry
accepts System values. Support for those host views at that entry still needs
a connector. K-means exercises mutable traversal inside the pinned Rust module.
The ordering and scoped-slice records describe the original host inputs,
results and reproduction steps. [Host renderer](../../core/Vive/RustHost.lean),
[ordering integration](../../core/bench/defradb-ordering/integration/direct/README.md)
and [scoped slices](../../core/bench/defradb-slices/README.md).

The storage pilot replaces one loop in the safe LZ4 decoder used by Regolith
0.2.1. Rust lends a mutable output slice to a synchronous Vive call. The
`mutbytes` procedure copies in forward order, so a later read can observe an
earlier write. The caller advances its cursor only after success. A short view
can retain a copied prefix on refusal. A small Rust bridge owns the unsafe
external call. With both safe codec features enabled, the original LZ4 sink
module still forbids unsafe code. Linking the intended provider is a host
obligation. [Vive loop and Rust bridge](../../ports/defradb/regolith_lz4/README.md).

The private Clang qualification used application `642779b5` and the original
Regolith write, flush, read and reopen test. All 30 captured SSTable blocks
and all 210 full or truncated decoder responses matched stock Rust. Over the
complete tape, compiler `f748260b` used 435,945 guest instructions, 6.85%
below the 468,003 from `e43ad3bf` and 0.72% above stock Rust's 432,818.
Elapsed database throughput requires a separate measurement.

The broader phases remain proposed. The
[port contract](research/defradb-2026-10-25/first-port-contract.md) defines the
required null/missing, numeric, residual-filter and pagination distinctions.

Use the ordering and traversal cases in the S1 corpus, then exercise this
handoff during S2.

1. Surface emits one ordering procedure through the admitted `nativeRust` path,
   preserving input ownership, result codes and the error exit. Core and
   Surface can then use that example to test a shared host-entry interface.
2. Core publishes the traversal plan, callback access, normal-return and host
   failure contracts. Surface maps one mutable-slice operation into that API
   and preserves original logical indices.
3. Both layers retain source-to-Core examples and rejection diagnostics for
   overlapping edits, read-only mutation and escaping borrows. They exercise
   generated code at the ordering and K-means host call sites.
4. Compare ordinary Vive, Rust and C++ with equivalent data and complete-call
   costs. Use those results to choose the next value/lowering extension and
   freeze the corresponding public summary.

## Provenance and proof boundary

The original **CoLang Rust/LLVM compiler** is pinned at
`81b6797043bb33dbe82459a21805ccd429ab61c3`. Inspected sources include
`DESIGN.md`, `VALUE_MODEL.md`, `COMPILER.md`,
`crates/co-sema/tests/body/linear_tasks.rs`,
`crates/co-runtime/src/task.rs`,
`crates/co-llvm-worker/tests/native_closure/tasks.rs`,
`crates/co-compiler/src/lower/proof_provenance.rs` and
`crates/co-ir/src/optimize/partition_range/validation.rs`.
They establish implementation ancestry and specific tested mechanisms. This
synthesis did not rebuild or independently audit that compiler. Its task
runtime uses native threads, leaving pool policy and backpressure as additional
engineering work.

The independent **CoLang systems work** at
`2e1614ad189f911498260097195af4cadc0c304f` was imported as **Vive Core**.
Its source paths include `DESIGN.md`, `Colang/Language.lean`,
`Colang/Frontend.lean`, `Colang/Memory.lean`, `Colang/NativeViews.lean`
and `bench/native/`. Current counterparts live under `core/`.
The common theorem covers finite modeled executions under linked primitive
laws. Earlier value/reactor studies retain their separate semantics unless
explicitly connected. Arbitrary generated native code, host adapters and
external toolchains retain the boundaries stated above.

The traversal references use
`9c1b103b8ba3367b63fef863ad9f3dbf4a8f0349`, including scoped traversal,
its Rust emitter and integration harness. Native fork elision is present at
`36aab0ad07b5aa3202da778969933102340c4320`. The public Rust host entry
was added in `d9de2e5`. Benchmark records name their own source and toolchain
identities.
