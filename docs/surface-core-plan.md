# Surface and Core implementation plan

Use this plan when a source-level change needs a corresponding Core behavior or a joint experiment. The [Surface plan](../surface/PLAN.md) and [Core plan](../core/PLAN.md) track work inside each layer. The [interface guide](../surface/CORE_INTERFACE.md) describes what crosses between them. For a supported language rule, consult the [paired references](spec/README.md).

## Release sequence and developer requests

**Finish a small, compatible release before expanding the platform matrix.**
This is the development plan, not a list of supported features. The baseline
is [draft 492, contract 504](spec/CHANGES.md) at `b56b9b0000`, not a stable
1.0 tag. Earlier studies below refer to their own revisions. The
[CPU policy](spec/CPU.md) and paired specifications govern what users can rely on.

### Order of work

1. **Stabilize the development build.** Keep deployed consumers pinned.
   [Update a copy by hand](migration.md) and compare the original
   results, writes, selected places, widths, refusal versus trap and cleanup.
   Include shadowed indices, mixed offset units, inclusive writable windows,
   bound evaluation after refusal, caller-block exits and saved Core reload.
   Require agreement through Reference and native clients, not just a valid
   parse. The [baseline CI run](https://github.com/vive-code-lang/vive/actions/runs/49468709015)
   failed on Linux x86-64 and macOS arm64. Requalify the corrected revision;
   a successful Linux ARM64 wheel job does not expand CPU support.
2. **Qualify the preview and run two acceptance tracks in parallel.**
   Release engineering checks clean installation, offline checking, a locked
   build/test and the [CPU release clients](spec/CPU.md#release-checks) on
   each advertised target. Surface freezes independent generation and repair
   tasks, graders, tools and meters before attempts ([#76](https://github.com/vive-code-lang/vive/issues/76)).
   The application leads agree on versions and expected results, then exercise
   matched stock and Vive-integrated CLIs ([#25](https://github.com/vive-code-lang/vive/issues/25)):
   identify actual worker calls, compare ordered postings including duplicates,
   writes, reopen, recovery and concurrent commits before measuring cost.
   A preview can report incomplete evidence; it cannot claim parity or 2x.
3. **Select the stable scope.** Before freezing production syntax, require
   the [S3 criteria](../surface/TOKENS.md), including success floors and all
   three cost ratios at most 0.50 per model. Require matched functionality,
   smaller complete deployment and competitive application performance for
   the DefraDB goal. Publish any remaining gaps rather than extrapolating
   from a kernel. Review public interfaces, standard imports, packages, ABI
   and migration, run both readers and all affected release clients on the
   same candidate, and retain immutable compatibility fixtures. Earlier
   valid 1.x programs must continue to work unchanged on later 1.x releases.
4. **Expand independently.** First qualify Linux ARM64, a reproducible
   host-to-target build and the first database-backed library needs. Then
   take native Windows, Wasm and device work one profile at a time. A
   platform, provider or optimization may advance independently once its
   own tests pass. None of the optional rows below holds up the base release.

### Admission rules for additions

- **Surface** owns concise spelling, inference, generated source and edits.
  **Core** owns the checked meaning of operations, ownership on each exit,
  reference behavior, proof obligations and native lowering. Use a library
  when existing checked operations suffice. Put OS effects in explicitly
  granted providers and distribution or analysis in tools. A new primitive
  needs a real caller, a missing enforceable contract and [paired review](spec/README.md).
- **Test the cost of not using it.** Compare the same minimal export and
  locked application before and after, with the feature absent, imported but
  unused, and used. Inspect link maps, stripped bytes, required libraries
  and data, startup, RSS, allocations and worker count. No new mandatory
  runtime, service, grant, heap allocation, thread, solver or data bundle;
  investigate any retained growth and block unexplained regressions.
- **Test useful work.** Predeclare the smallest win and regression limits
  for each workload before measurement. Compare equivalent outcomes, including
  refusal, visible writes and cleanup. Measure cold and edited build time,
  peak memory, throughput and tail latency across input sizes and concurrency
  through saturation. Use [paired runs](../benchmarks/POLICY.md). An unresolved
  result keeps the existing default. Count agent context, tool responses,
  retries and failures, not just source length; keep development examples
  out of held-out tasks. If a change fails, keep the control and record why.

### Decisions by request

**Protect** means qualify the existing subset for release, not the entire
request. **Next** means the first bounded extension after its prerequisites.
**Pilot** requires a measured caller before adoption. **Later** has an
explicit dependency. Numbers refer to the developer request list.

#### Platforms and distribution

| ID | Decision and owner | First deliverable and limit |
| --- | --- | --- |
| 1 | Later: Windows native, Core host team | After the target harness, test Win32 file and process providers, paths, handle inheritance, pipes, exit status, cancellation and exactly-once close on Windows. WSL is not a Windows pass. |
| 2 | Next: Linux ARM64, release engineering | Start with the [compiler wheel](../python/README.md); run native package, ABI, concurrency and CPU clients on hardware. Record unsupported interfaces separately. |
| 3 | Later: iOS and Android, SDK team | After cross-builds, ship an embedded library per SDK with simulator and device tests for lifecycle, memory and cancellation. No desktop process assumptions. |
| 4 | Pilot: Wasm, Core backend | Begin with a pure checked byte kernel, bounded memory, explicit imports and Reference parity. The numeric prototype is not a package backend. Measure download and instantiation cost. |
| 5 | Next: cross-compilation, build tools | Pin host, target triple, SDK/sysroot, compiler, linker and providers in the build identity. Start Linux x86-64 to ARM64. Refuse missing inputs; run the product on the destination. |
| 6 | Protect installation; next: one-step SDK | One versioned command per qualified host, verified artifacts, offline reuse, rollback and a clean-machine smoke test. Distinguish compiler installation from required native tools and licensed device SDKs. |

#### System libraries

| ID | Decision and owner | First deliverable and limit |
| --- | --- | --- |
| 7 | Next: optional networking packages | Build a bounded streaming HTTP client and server over [TCP](../core/std/os.md); use a maintained TLS provider with verification. Add WebSockets after partial reads, backpressure, cancellation and close tests. No network stack in a leaf export. |
| 8 | Pilot: event I/O, Core providers | Compare epoll and kqueue against blocking I/O with bounded outstanding buffers. Separate readiness from completion; qualify io_uring and Windows IOCP only with cancel/drain and safe buffer reuse. |
| 9 | Later: PTYs and terminal control, host library | Require an interactive caller. Test resize, child exit, partial writes and restoration of terminal state on every exit; keep platform differences explicit. |
| 10 | Next: time library | Separate monotonic durations from wall time. Put calendar conversion in pure code and pin optional zone data. Test ambiguous and nonexistent local times. |
| 11 | Pilot: regex library | Start with bounded matching and explicit limits on pattern size, compilation memory and work. Compare with direct scans. No implicit backtracking engine or syntax. |
| 12 | Pilot: streaming codecs | Select deflate and zstd separately. Check interoperability, truncated input, output limits and scratch reuse; measure deployed bytes including providers. |
| 13 | Next: optional trusted providers | Expose OS secure randomness separately from deterministic test generators. Bind reviewed encryption and signature implementations with explicit key custody, error handling and test vectors. No new cryptographic algorithms. |
| 14 | Next: host capabilities | Grant environment access, file watching and signals separately. Test missing variables, watch overflow/rescan and shutdown. Never rely on watcher events alone for cache validity. |

#### Language and interop

| ID | Decision and owner | First deliverable and limit |
| --- | --- | --- |
| 15 | Protect interfaces, Surface and Core | Use [existing interfaces and associated types](../core/spec/SPEC.md#interfaces-and-dynamic-dispatch). Test ambiguity, exit contracts and specialization size. Do not add a second trait system or default dynamic dispatch. |
| 16 | Protect stored closures, Surface and Core | Use the existing single-method environment. Check read, edit and move captures, escape, mobility and disposal. Require evidence before broader escaping callbacks; no implicit boxing or GC. |
| 17 | Pilot: generated codecs, Surface tools | Generate ordinary checked functions against [library codecs](../core/std/serialization.md) from explicit versioned tags, widths and defaults. Compare old/new golden bytes, malformed inputs, unknown fields and size against handwritten code. No runtime reflection or raw memory dumps. |
| 18 | Pilot: owning Rust, Core ABI team | Keep borrowed bindings as the portable control. Expand the experimental Linux x86-64 ELF subset one ABI at a time only after allocator, move, refusal, unwind boundary and single-disposal tests. |
| 19 | Later: Swift and Kotlin, SDK team | After 3 and a stable C boundary, generate Swift and Kotlin/JNI wrappers. Test scoped borrows, thread affinity, release and app teardown on devices. |
| 20 | Later: JS/TS, SDK team | After 4, generate typed Wasm adapters. Test 64-bit values, view invalidation on memory growth, copies, explicit release and browser/runtime agreement. |

#### Agent tools

| ID | Decision and owner | First deliverable and limit |
| --- | --- | --- |
| 21 | Next: compiler service, tooling | Reuse [language server](../editors/vive/README.md) and compiler sessions. Offer a thin optional MCP adapter, read-only first, with revision checks, per-workspace isolation, cancellation and bounded caches. Keep CLI parity. |
| 22 | Protect diagnostics; next: checked fixes | Extend existing quick fixes with stable codes, exact spans, expected revision and minimal edits. Reject stale or ambiguous fixes; recheck before applying. Measure successful repairs and total tokens. |
| 23 | Protect [batch edits](../surface/EDITING.md#edit-several-definitions-together); next: semantic refactors | Resolve rename, move and signature changes across affected callers. Preview, recheck contracts and rerun required proofs before publishing. Reject lost obligations or unknown coverage in preservation mode. Coverage alone is not proof. |
| 24 | Next: effect diff, Core facts and Surface presentation | Extend changed contracts to compare reads, writes, allocations, grants and refusal/fault paths by exit and impacted caller. Separate required authority, possible behavior and measured counts. Mark unknown foreign effects explicitly. |
| 25 | Pilot: isolated runs, host runner | Enforce per-run file, network, process and resource limits outside the compiler. Test denied operations and cleanup. Refuse sandbox mode if enforcement is unavailable; language grants alone do not isolate native code. |
| 26 | Pilot: bounded replay, tools | Record revision, inputs, seeds, modeled provider results and scheduling decisions where supported. Reproduce the first divergence. Omit sensitive data and report missing events; no promise to replay arbitrary native failures. |
| 27 | Protect [profiling and sanitizers](../core/design/debugging.md); next: fuzz drivers | Generate opt-in test harnesses from checked inputs, compare Reference and native outcomes and minimize failures into regression cases. No instrumentation in ordinary release builds. |
| 28 | Next: incremental rebuilds, compiler and package tools | Compare cold, no-op, private, public and provider edits. Invalidate on dependency, negative lookup, flag or target changes. Require identical diagnostics, outputs and proof dependencies before crediting speedups. |
| 29 | Next: examples and skills, documentation | Extract small versioned, executable examples by task with expected refusals. Retrieve only relevant pieces. Compare against the [agent guide](agent-guide.md) with equal budgets and disjoint evaluation tasks. |

#### Verification and performance

| ID | Decision and owner | First deliverable and limit |
| --- | --- | --- |
| 30 | Next: application proof automation, Core | Start from [per-entry gaps](../core/design/checked-declarations.md#check-proof-coverage) in a real storage caller. Automate repeated obligations with independently checked evidence and list residual assumptions. No proof runtime. |
| 31 | Pilot: SMT refinements, Core tooling | Keep inexpensive range checks first. Try a bounded offline solver for one unresolved obligation; independently check certificates. Timeout or unknown must not grant admission or remove a guard. |
| 32 | Protect scoped deadlock checks, Core | Exercise the existing [deadlock_free model](../surface/spec/SPEC.md#check-locks-joins-and-channels-for-deadlock) on tasks, locks and channels including failed launches and cancellation. Reject unresolved waits. Do not promise termination, fairness or progress of arbitrary OS calls. |
| 33 | Pilot: portable SIMD and automatic vectorization, Core | Extend packed operations and measured backend selection with scalar fallback. Verify tails, aliasing, alignment, overflow, floating-point policy and refusal order against scalar results. Count all retained variants. |
| 34 | Pilot: optional async runtime, library and Core | After 8, test a bounded executor on a real service against blocking and pooled baselines. Account for queue limits, cancellation, shutdown, worker stacks and idle cost. No global executor or per-item spawning. |

### Independent source and exit evidence

The [Rattle comparison](research/rattle.md) adds a correctness check to
stabilization and a sequence of experiments to existing requests. Only the
source check belongs before syntax lock. Keep one Surface grammar, Core's
existing exits and the independent authoring and compatibility gates.

1. **Before lock, Surface:** derive expected bindings and observations without
   consulting the lowered graph. Compare renamed and shadowed inputs, earlier
   reads before later edits, forwarding, generated signatures and inert
   declarations. Use both equal and distinct values. Check admission separately
   from execution, then compare Reference and native callers on the candidate.
   Investigate every disagreement or unexpected refusal before sign-off.
   Keep these public development controls out of held-out tasks.
2. **Package trial, requests 22-24, 28 and 30:** Surface identifies the
   original operation and selection; Core supplies the precise claim, exit,
   supporting facts, proof dependencies and provider assumptions. Distinguish
   refutation, unsupported operations and exhausted search from successful
   replay. Reject evidence for a changed statement, graph or provider.
   Compare fresh and reused builds after retargeting a re-export, introducing
   an error, repairing it and undoing the edit. Compare outcomes and diagnostics,
   not cache hits. Keep fast feedback separate from publication checks.
3. **Library and concurrency, requests 8, 32 and 34:** check prefix edits,
   staged commit, short transfers and cancellation in a real caller. Try
   inferring descending lock ranks and show a cycle when no order exists.
   Check feasible schedules separately: combined branches can introduce
   spurious cycles, and lock ranks do not cover channels or provider progress.
4. **Optimization, requests 30, 31 and 33:** independently check range
   evidence before removing a guard. Compare shared and specialized bodies
   under a work budget. Require vector candidates to preserve the first
   failure, prior writes, untouched suffix and cleanup under overlap and
   partial tails. Retain the scalar path when validation fails. Apply the
   admission rules above on both targets. A later machine-code study can
   start with one decoded scalar worker under an explicit ABI, not a claim
   about the whole C toolchain.

### First joint deliverable

Use a real package migration as the first end-to-end agent task. Preview a
move and a signature change, return the compact contract diff, invalidate
the affected callers, then compare the edited build with a clean one.
Include a stale source, a changed provider, a lost loan and a changed refusal
path. Record repair success, proof coverage, tokens, build latency, peak
memory and retained bytes. This tests requests 22-24 and 28 together without
adding syntax. Keep the application and independent authoring work running
in parallel; do not reuse this development example as a held-out task.

### Package trial checkpoint

[Package review](../surface/EDITING.md#compare-two-package-trees) now
compares two admitted package trees without publishing an edit. The
[integration test](../surface/tests/editing/test_package_review.py)
moves the packet policy, adds a parameter and updates the caller. Run
`python3 -m unittest surface.tests.editing.test_package_review` from a
checkout with `packageCore` and Clang. The six independent observations
cover empty, zero, nonzero, unaligned, short and maximum-offset inputs.
The other cases exercise provider replacement, stale input, changed
refusal, an invalid loan and a write propagated to an unchanged caller.

At `9cc478ad2f`, a Linux x86-64 development run using the `b56b9b0000`
compiler produced identical 15,016-byte shared libraries from the edited
warm and clean builds. The first rebuild after the edit checked two workers
and reused the reader; a clean build checked three. Single process samples
including startup were 173 ms warm and 179 ms clean, with peak resident
sizes of 94,372 and 94,388 KiB respectively. These do not establish a
speedup. The two-tree review took 100 ms and 58,184 KiB.

For this edit, the review reply took 308 cl100k_base and 322 o200k_base
tokens. The separate old and new contract and call graph replies totaled
1,184 and 1,219 tokens respectively (tiktoken 0.12.0, compact sorted JSON,
each reply counted separately). The review omits unchanged detail. These
are output sizes, not authoring costs or evidence of a 2x improvement.

Next, run the [batch proof reader](../surface/EDITING.md#read-the-result)
on the candidate and compare coverage and assumptions for the changed
worker and caller. The two-tree trial does not run that reader or measure
agent repair success. Keep the [paired run schedule](../surface/authoring/acceptance/README.md#plan-paired-runs)
separate from this public development fixture.

## Where to resume

For the application, authoring and traversal decisions, start with the current experiments below. The [research experiment record](research/math-corpus-coverage/experiments.md) retains the separate diagnostic and optimizer studies; neither is a prerequisite for evaluating the application.

| Question | Start with | What the experiment needs to establish |
| --- | --- | --- |
| Can a Vive caller distinguish two index postings for the same label? | The [stock duplicate-label history](vive/results/defradb-duplicate-label-20261211.json) and the [two checked Vive callers](../surface/tests/algorithms/defradb-posting-key/pairs/README.md) | Yes for the Go v1.2.0 format: both callers preserve both document IDs in order and distinguish the moved posting from the surviving sibling. The Surface treatment uses existing borrowed windows and `std.bytes.equal`; do not add a pair iterator for this case. Cross-engine checks must compare logical document roles, not raw IDs. |
| Does the proposed traversal cover a visitor that needs both the prior byte and its full index? | The [indexed rewrite and refusal controls](../surface/tests/libraries/scoped-traversal-bridge/indexed-rewrite/check.py) | The private bridge covers this case. For the first selector trial, use the narrower named **total** visitor, not a callback with arbitrary failure. Keep first-pass witnesses around the split and distinguish no-start fallback from failure after a visit. |
| Is the cohort being scored the one its owners registered? | The [registration binding](../surface/authoring/acceptance/README.md#before-a-real-cohort) | Before the first request, retain the registration and its digest independently. At scoring, supply both; a self-consistent file created after seeing attempts is not evidence of a freeze. |
| Would every execution reach the original operation if the optimizer moved it earlier? | The [Core motion study](#6-core-prove-one-projection-step-against-the-actual-reference-machine) and [placement fixtures](../core/tests/integration/loop_plans/motion-placement.vive) | Distinguish an exit that bypasses the operation, a cycle that can avoid it, an intervening call of unknown duration and a changed operand. Even if every path reaches the operation, moving it can change which failure a caller sees first. |
| Can the one-join selector's 64-bit arithmetic represent every valid logical index? | [Word-to-Plan proof](../core/bench/concurrency/TraversalWords.lean) | Yes, for its width-one split and in-bounds walks, including high-bit lengths. This does not admit the selector: the shipping wheel at `5381906282` rejects `traverse data with mark;` from prototype `1a7745fa1` with `S_SYNTAX`, while the existing identifier `traverse` checks, lowers and returns `7` on input `7`. |
| Can a diagnostic query reuse a parsed module? | The [Surface diagnostic study](#5-surface-separate-recovery-evidence-from-a-repair-suggestion) and [local-call fixtures](../surface/tests/editing/diagnostic-islands/README.md) | Compare complete diagnostics and query cost on the same inputs with fresh and reused parsing. A caller blocked by a failed dependency still needs a distinct report. |

For [#75](https://github.com/vive-code-lang/vive/issues/75), the
[archived selector trial](../surface/tests/libraries/scoped-traversal-bridge/README.md#try-the-saved-selector-on-an-authored-subwindow-75)
now distinguishes a subwindow's logical index from its offset in the parent.
It also distinguishes a failed join after a visible write from a refused
launch before either worker starts. The [current-source port](../surface/tests/libraries/scoped-traversal-bridge/README.md#current-source-opt-in-port)
passes those cases for both inline and shared calls with an explicit opt-in.
It leaves the shipping grammar and package pipeline unchanged. Before
promoting it, qualify a real caller that benefits from this narrow visitor
and review the paired specs. No evidence here admits fallible visitors.
The [descending-key measurements](../benchmarks/results/2026-12-12-descending-keys/README.md)
rule out one fresh worker per field on the four measured populations. Keep
the byte complement serial. Only the whole-corpus ordered batch approached
a useful split; measure actual bulk index creation and verify identical
ordered postings before adopting a batch policy. This is not a syntax gate.

## When the change crosses layers

1. Start with the caller. Identify an observable value, refusal, mutation or cleanup that the program needs. The [collection cases](#1-restore-collision-and-cleanup-evidence) show how to specify those observations independently of the provider.
2. Trace the [producer and its caller](#2-confirm-the-borrowed-iterator-boundary-and-select-a-pair-transport). Surface identifies the logical owner and permitted use. Core determines which places are live on each exit and which parent a result borrows. Compare those facts for the selected producer.
3. Exercise the relevant route from the [repository test map](repository-architecture.md#test-locations-and-entry-points). For a public contract change, update the [paired specifications](spec/README.md) and [find the guide that owns the change](documentation.md) so the reader sees the new behavior in the same commit. For a research result, record the question, tested revision, observations and remaining cases in the study.
4. Use the [application and authoring protocols](#3-freeze-authoring-tasks-and-agree-on-the-application-oracle) for claims about a complete database workflow or agent task. Each needs its own independent expected behavior and comparison population.

## Recorded implementation plan

The sequence below starts at Vive `7c9ec2a67`. It records the decisions, evidence and proposed follow-ups through [the shared signed-call proof at `d026ced44b`](https://github.com/vive-code-lang/vive/commit/d026ced44b066e337c1d69583003a58e4472602c). Read counts, source-lock comparisons and statements about pending work at the revision specified in each section. Check the owning plan or issue for subsequent decisions.

At the baseline, seven Core-backed value facades exposed 101 operations. The Surface agent reported 2,530 component tests with exit 0. Vector deduplication, vector resizing and the deque consuming iterator had landed. The deque range-drain study covered six independent histories and 12 Reference observations.

Claude Opus 5.5 reviewed the ordering. The first change restores hashmap
collision coverage, the borrowed iterator gets a typed-map comparison before
public exposure, and held-out evaluation inputs are frozen before the next new
public feature slice. The write/reopen/indexed-read candidate below provides a
single application direction for evaluating a pair result and subsequent
language work. The two deque operations have different ownership transitions,
so their qualification packets remain distinct and can share a native observer.

### 1. Restore collision and cleanup evidence

Surface adds current-placement cases for map entry removal and upsert. Preserve
the historical rows. Verify that the new keys actually collide under the
provider's current placement, record the wrap and displacement, then check
stored pairs and surviving entries after removal and replacement. Preserve the
plain-removal control from `88f316b91`. Ask Core for a supported way to observe
placement if the current test probe needs to grow. Public map order remains
unspecified. For pair-yielding iterator work, prove that each colliding entry
is yielded exactly once when that API is available.

Then qualify [deque range drain](../surface/tests/stdlib/deque-drain/QUALIFIED.md).
Replay the six frozen histories through Surface, Core admission, Reference and
native C at O0 and O2 in both call modes. Independently specify the allocation
and release observations. Check the exact outcome tags and payloads, one initial
allocation attempt, the release of the original backing after every successful
initialization, and zero live blocks at exit. Identify refusal, early cleanup
and ordinary exhaustion separately. The already-claimed deque consuming
iterator qualifies with its own owner.

The [word-map placement probe](../surface/tests/stdlib/hashmap-remove-entry/QUALIFIED.md#placement-correction-2026-11-23)
checks live slots and homes in the production provider. The
[maintained deque replay](../surface/tests/stdlib/deque-drain/QUALIFIED.md#maintained-native-replay-2026-11-23)
adds a partial-drain finish refusal and verifies the release of the original
backing in both native call modes.

The [hash collection replay](../surface/tests/stdlib/HASH-NATIVE.md) checks
native release on the word-map drain and into-iterator paths. It also tracks
the word-set cell and directory allocations through both growth stages and
each reachable allocation denial.

### 2. Confirm the borrowed iterator boundary and select a pair transport

Surface has landed transport declarations, provider binding, carrier routing,
lexical checks and copied-word lowering. Public role syntax defers admission
at `90110e920`. The admission fix at `83d791f01` uses the selected producer's
instantiated output and registers public anchored roles. The Surface team
reported the component suite passing at that checkpoint. Joint review covers
the public producer and carrier mapping, including the exact parent, carrier
agreement across acquisitions, and loan origin. The
[exact-carrier regression](../surface/tests/component/test_anchored_provider_carriers.py)
checks two acquisitions with one parent and the same shape but distinct Core
nominals. Either carrier admits on its own. Two acquisitions of one Surface
role must agree on the full Core carrier. The
[typed `std.map` control](../core/tests/integration/typed_modules/map_iteration.vive)
already admitted borrowed key/value pairs and refused a wrong live anchor at
`90110e920`. Name the concrete client requirement for an additional facade.

The borrowed iterator now exposes five deque operations. Its
[Reference packet](../surface/tests/stdlib/deque-iter/QUALIFIED.md) checks
normal iteration, early exit, exhaustion, restored parent access, and static
refusals for escape, conflicting access and an incorrect loan origin. The
[native replay](../surface/tests/stdlib/deque-iter/NATIVE.md) checks both call
modes, result publication, and exact closure and release after successful or
refused growth. The [provider composition test](../surface/tests/component/test_byte_module_dag.py)
includes mismatched authorities as well as valid composition after removal of
the global leaf fence. The full component rerun at `f642ddc82` passed all
2,533 tests with exit 0.

The [catalog walk](../surface/design/pair-yield-transport.md) identifies a
paired key/value read served by typed `std.map`. The typed module control
passes on Reference and native C at `f642ddc82`, including a wrong-anchor
admission refusal. Use the application workflow selected below to determine
whether it also needs the word hashmap. The
[private pair replay](../surface/tests/stdlib/hashmap-pair/QUALIFIED.md)
qualifies a flat outcome for `drain_next` and `into_next` over the existing
Core producers. If the workflow needs the word hashmap, review that exact
outcome and retained edit-owner shape before adding it to the public facade.
Test entry tickets, filter cursors and general
owning sums through their own custody cases when a consumer needs them.

Core owns admission, native ABI and runtime changes. Joint review covers the
exact producer, its physical exits, loan origins and the emitted native
boundary. Record changes to public contracts in the paired references.

### 3. Freeze authoring tasks and agree on the application oracle

Start [the held-out authoring comparison](https://github.com/vive-code-lang/vive/issues/76)
in parallel with qualification. Record the baseline revision and freeze the
independent tasks, graders, equivalent Core and Surface capabilities, model
versions, token counting and budgets before the next new public feature slice.
Follow the [registration protocol](../surface/authoring/acceptance/REGISTRATION.md)
and keep held-out tasks with the evaluation owners until execution. Include
failed attempts and repairs in total cost. For each model, each required
Surface/Core ratio must be at most 0.50: paired median source cost for each
tokenizer, paired median provider cost, and failure-inclusive cost per
accepted task. Report success floors and undefined ratios separately.

The DefraDB leads jointly own [baseline and oracle agreement](https://github.com/vive-code-lang/vive/issues/25).
The [write, reopen and indexed-read history](vive/10-defradb-parity.md#proposed-first-workflow-for-25)
now has stock physical observations and a bounded Vive service control. The
[Surface projection](../surface/tests/algorithms/defradb-posting-key/README.md)
also reads three actual Go keys; it is not the database or the independent
observer. In the [duplicate-label experiment](../experiments/defra_duplicate_label.py)
the sibling's posting and its mapping survived a change to the original.
The [paired consumer replay](../surface/tests/algorithms/defradb-posting-key/pairs/README.md)
now uses those real Go key bytes, not just two synthetic IDs. The
[Rust release replay](vive/results/defradb-rust-duplicate-label-20261211.json)
independently found the same logical roles and multiplicities in Regolith.
Use the release pins and physical observers for stock compatibility and the
Rust-hosted indexed port for the next application run. The [execution witness](../surface/tests/algorithms/storage-uvarint/document-index/README.md#observe-calls-to-the-ports-native-worker)
qualifies the actual Rust binding and Core worker independently. Next, run
same-pin stock and installed CLIs and identify which operation entered that
worker. Neither the linked key client nor the stock-engine receipts answer
that question.
Measure deployment size and performance only on matched capabilities.

The [registration structure check](../surface/authoring/acceptance/README.md#before-a-real-cohort)
can validate the planned roster before model attempts. The bounded Vive service
has a fresh write/reopen receipt linked from the proposed DefraDB workflow.
Register a common per-treatment attempt cap before collecting data. The
[v2 accountant](../surface/authoring/acceptance/README.md#before-a-real-cohort)
keeps over-budget attempts and costs but disqualifies the sample. An independent
task custodian and qualified meters are still necessary; a reviewed design
alone cannot replace them.

### 4. Close the paired specification

The goal is a versioned reference whose supported claims are backed by
reviewed source and observed behavior. An editorial pass alone does not
close the implementation or application plan. Keep each gate explicit:

| Gate | Evidence needed to close it |
| --- | --- |
| Reader parity | Run `python3 scripts/specs.py --write` after authored changes and retain both Markdown/HTML editions. Preserve VC/SF/RP IDs and the SSH example. Match advertised facade signatures and provider names to source. |
| Reviewed interface | Compare the publishing revision with `docs/spec/sources.lock.json`; classify changes to authority, exits, interpretation, availability and native/host entry separately from implementation-only changes. Reconcile both texts and record the review before advancing the lock. |
| Current executable evidence | Run the applicable Core and CPU suites from the [spec workflow](spec/README.md#normal-commands). Run the signed and comparator receivers in [handover order](../HANDOVER.md#7-first-action-and-roadmap) on matching tools. Keep expected refusals, actual status and output, source/tool identities, and native host and target with the report. |
| Public mutable traversal | [#75](https://github.com/vive-code-lang/vive/issues/75) needs a jointly selected admission point. Decide whether a checked single-cell operation returning a result fits the total-visitor contract before porting syntax; specify refusal before launch separately from failure after a visitor ran. Do not retry a partially applied rewrite. |
| Programme acceptance | [#25](https://github.com/vive-code-lang/vive/issues/25) needs the joint oracle and run; [#76](https://github.com/vive-code-lang/vive/issues/76) needs qualified meters, independent held-out tasks, success floors and the three measured cost ratios per model. Neither can be closed by spec conformance. |

The D341/C353 paired check passed through `5097d87c5a`. The source lock
still names `0301ce5e0b`. Intersect `git diff --name-only 0301ce5e0b
725f6afbb` with the existing lock: 35 locked paths changed, 31 under
`core/` and four under `surface/`. Review them in groups rather than treating
the passing reader as approval:

| Scope | Locked paths | Boundary and evidence to review |
| --- | ---: | --- |
| Core compiler and IEEE runtime | 10 | Closed nonfaulting calls must not acquire a fault-case loan requirement (VC-002/005). Review guarded loop and record transformations separately from native layout, strict square root, floating flags and host admission (VC-013). Use the maintained requirement, ordered-loop and IEEE checks. |
| Surface compiler | 13 | Review exact anchored authority and parent identity (VC-005), one-root task capture (VC-008), and provider leaf composition (VC-012). For [#517](https://github.com/vive-code-lang/vive/issues/517), both unmodified executable-backed suites passed at `90065bab72` using wheel `5381906282` (identical Core tree): one carrier test and five iterator tests, both processes exit 0, no skips. The bare same-carrier producer rejects with `S_LIBRARY`; anchored `.value` rejects with `S_RESOURCE`. This closes that regression, not the other lock reviews. |
| Standard libraries and their reference | 5 | Review deque drain/consume, map destruction and vector resize/dedup against the actual selected provider declarations. A shared carrier does not merge nominal ownership or finalizers. Keep the producing fixture revisions. |
| Executable fixture sources | 3 | Review object storage and typed lanes against their independent expectations, including the unlocked files below. Distinguish behavior-preservation runs from proof that a native optimization was selected. |
| Surface facade and client | 4 | Check `surface/std/{deque,hashmap,vector}.vive` and `surface/tests/stdlib/hashmap-remove-entry/application.vive` against exact provider custody, exits and the producing fixture revision. |

The object-storage expectations live in `core/tests/integration/objects/`
(`check.py` and `client.c`); the floating environment and `errno` expectations
also use `core/tests/integration/typed_lanes/float_state.c`. These are required
review material even though they are not in this lock. On refresh, record
whether the inventory covers interface examples only or also includes their
oracle files. A passing typed-lane check exercises both byte lanes and the
VC-013 floating environment; report the actual C compiler, since only the
Clang treatment can exercise the strict builtin path.

The four new Core source files are separate from that intersection:
`Optimize/Loops/Arithmetic.lean`, `Optimize/Loops/FieldRanges.lean`,
`Optimize/RecordFields/Exchange.lean` and `SSA/FloatFacts.lean` under
`core/Vive/Core/`. Review their call sites and inventory inclusion before
advancing the shared lock. The refresh command records a revision and
reason; it does not discover files or perform review.

Under `core/`, the Linux count-four build source `9c8007be3` differs from
`5097d87c5a` only in the paired Core reader files and the Surface binder
guard for #517. That comparison is neither executable identity nor a
rerun. Recover raw receipts and executable identity for the pinned replay,
and run current qualification on matching Lean 4.19.0 tools. Run the
signed scalar receiver first; retain each stage's exit and output before
continuing in handover order.

## Research follow-ups after the bounded pilots

Keep the [decision receipt and explicit-wide results](research/math-corpus-coverage/experiments.md#revalidate-a-closed-decision-receipt)
as regression controls. The receipt still checks the current graph and
skips only deterministic evaluation. Equal mathematical outputs do not
make narrow intermediates equivalent. Lookup, loop placement and signed
predicate lowering now have bounded replays. Scalar return drafts have a
read-only preview and a three-pair development trial.
None advances
[#25](https://github.com/vive-code-lang/vive/issues/25),
[#75](https://github.com/vive-code-lang/vive/issues/75) or
[#76](https://github.com/vive-code-lang/vive/issues/76), refreshes the paired
lock, or changes grammar, ABI, optimization defaults or the 2x authoring gate.

### 1. Surface: refresh dependencies when a lookup stays empty

[Incremental Type-Checking for Free](https://aronzwaan.github.io/assets/oopsla22.pdf)
sections 4.1-4.3, figures 8-9: an edge can leave a query answer unchanged while
changing what might invalidate it later. The technique does not handle
shadowing as described in section 4.2. [Scope States](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ECOOP.2021.1)
sections 3.2-3.3 explains why even a negative answer needs a complete search.
Start at `core/Vive/Surface/Resolve/Names.lean` on a complete acyclic package.
In one witness, `p.pick` stays missing when `p` is retargeted, then resolves
when the new module declares it. Separately test missing -> private -> public
returning `17` -> same-signature body returning `29` -> missing. Revalidate
the ordered lookup, including local priority; never reuse a failed or
unfinished load. Zero cold/warm mismatch in diagnostics, origins or executed
outcomes is required. Measure complete read-only query CPU and peak RSS
against cold, not time saved by skipping execution of a fixture. No change to
the snapshot-checked writer.

The [lookup replay](research/math-corpus-coverage/experiments.md#refresh-a-missing-surface-lookup-after-retargeting)
matched cold decisions and refreshed the dependency through both edits.
Keep the test; only reopen deployment if whole-query costs improve when
reusing actual checked work in a realistic package.

### 2. Core: validate placement separately from value equivalence

[Tristan and Leroy's verified Lazy Code Motion validator](https://xavierleroy.org/publi/validation-LCM.pdf)
sections 4.2-4.3 and 7.3 separates value availability from safe anticipation:
moving a division across a branch, loop, or divergent call can introduce a
new failure even if the values agree on paths reaching the original site.
[Crellvm](https://sf.snu.ac.kr/publications/crellvm.pdf) section 1.1 motivates
checking the actual selected transformation, not a parallel example. Begin
with `core/tests/integration/loop_plans/motion.vive`: `observe_motion` at
`mode=0, src=01fe, cursor=0, x=2, y=1` expects `(status,last,value)=(0,1,48)`;
missing or doubling the recurrence update gives `31` or `65`. Keep the
zero-trip `chase` and empty-first-lap `peeled` cases. Mutate an initializer to
use checked division before the guard: the placement check must reject it.
Compare ordinary Reference and selected native code with the pass on/off
at Clang `-O0`/`-O2`. Unknown results must not justify a plan. Do not add a
proof runtime or claim that a checked plan certifies the renderer or compiler.

The [selected-motion replay](research/math-corpus-coverage/experiments.md#validate-the-selected-core-motion-plan)
distinguished value and placement mutations, traced the actual speed
bodies separately, and retained the unchanged native matrix. Continue
with the signed-predicate pilot rather than generalizing motion from two
loops.

### 3. Joint: prove one actual signed predicate lowering

[LeanMLIR](https://drops.dagstuhl.de/storage/00lipics/lipics-vol309-itp2024/LIPIcs.ITP.2024.9/LIPIcs.ITP.2024.9.pdf)
sections 3-5 shows how to connect local denotation to an enclosing program.
Do not import LLVM poison semantics. Start with a Surface signed `a > b`
used both as a value and in a branch. Compare the source's signed predicate
against the actual checked `emit-core-export` result, not hand-written
surrogate Core. Run all 49 pairs from `[-3,3]`, separately test minimum,
maximum and equality, and reject missing bias (`0,-1`), swapped operands
and swapped branch destinations. Compare inline and shared native rendering
at Clang `-O0`/`-O2`. Scope the modeled result to scalars, with effects,
ownership, C compilation and adapters explicitly outside the theorem.

The [signed-predicate study](research/math-corpus-coverage/experiments.md#qualify-a-signed-predicate-against-its-checked-export)
now checks the actual generated frames in all four forms. Keep it opt-in.
The next Core proof step, if another real lowering needs the same machinery,
is to prove the checked-graph-to-expression projection against Reference;
do not make an unproved projector a compiler admission gate.

[Alive-Infer](https://arxiv.org/html/1611.05980v3) sections 2-3 is a
separate lead for proposing guards if existing facts miss a case; samples
may guide search, never establish the precondition.

### 4. Surface: measure typed drafts without adding executable holes

[Hazelnut](https://arxiv.org/html/1607.04180v5) sections 3.3 and 4 lets an
edit defer a type obligation while keeping the surrounding draft meaningful.
Try one read-only scalar expression or result payload in
[Surface editing](../surface/EDITING.md), against the same text-only repair
context. Applying an edit still requires fresh checking; a preview grants no
authority and is never an executable hole. Use the
[OpenAI grader-audit methodology](https://openai.com/index/separating-signal-from-noise-coding-evaluations/):
an independent grader must accept a behaviorally equivalent repair and
reject wrong nominal/failure mutations before a held-out comparison. Include
stale context, a valid later occurrence and a preserved trap. Count complete
task cost, including retrieval, repair failures and validation. Only expand
to custody if a separate pending-duty oracle is ready.

The [scalar return study](../surface/tests/editing/typed-draft/README.md)
used a statement index and token range from one captured source revision.
Replay it with the registered frontend. For a new trial, select the exact
return payload in the captured body, then replace it with a [typed
hole](../editors/vive/README.md#typed-holes) in a scratch copy. Read
`expected` from `./vive holes` for the result type and any required loan
origins. Submit a completed body through the [checked
writer](../surface/EDITING.md) with the original revision. Include the
provider in that revision when supplied separately. A private edit can
leave the public API unchanged.

Start with the whole return payload. Give both arms the same task, writer,
revision check and inspection options. Keep held-out expectations outside
the prompt and unfinished drafts out of executable programs.

The [first paired trial](research/math-corpus-coverage/experiments.md#preview-a-scalar-surface-return-without-executable-holes)
accepted one typed repair and no text-only repair. Both arms failed the
nominal and branch tasks. Separate knowledge of legal nominal conversion
from the mechanical burden of reproducing a whole body. Before another
model trial, compare fixed payloads against a revision-checked exact
splice. Exercise adjacent comments, overlapping returns, stale tokens,
and type errors; the same writer must reject any candidate that does not
produce the required checked program. Pair a later trial on fresh tasks,
holding the language examples and output shape fixed between arms.

The [fixed splice controls](research/math-corpus-coverage/experiments.md#splice-a-fixed-payload-without-reprinting-its-context)
remove the need to reprint the branch and keep the normal writer
authoritative. The [four fresh payload pairs](research/math-corpus-coverage/experiments.md#compare-fresh-payload-only-repairs)
tied at 2/4 first-attempt and 3/4 final. Leave typed context opt-in.
The [executed arithmetic example](research/math-corpus-coverage/experiments.md#compare-an-executed-checked-arithmetic-example)
beat diagnostics alone on four new tasks (4/4 versus 2/4 final).
The [length-matched trial](research/math-corpus-coverage/experiments.md#compare-equal-length-executed-examples-on-new-tasks)
completed with identical outcomes in both arms: four of four near tasks
and one of four transfer tasks accepted. Do not promote the earlier
four-pair observation into a guidance or syntax default; the comparator
matters. Keep the checked writer and independent behavior grader.

### 5. Surface: separate recovery evidence from a repair suggestion

[Total Type Error Localization and Recovery with Holes](https://hazel.org/papers/marking-popl24.pdf)
sections 2 and 4 separates local error marks, unknown types and inconsistent
nonlocal constraints. Test a read-only diagnostic on a parseable module with
one wrong nominal and one independent unresolved name. Record which expected
fact is known at each authored token and which facts depend on a blocked
subexpression. Require that changing an unrelated healthy declaration does not
relocate either diagnostic, that fixing one reveals or preserves the other
appropriately, and that no result is inferred from a same-layout nominal.
Compare against the current first-failure diagnostic and report the useful
independent repair information, not the number of new messages.

[Hazelnut Live](https://arxiv.org/html/1805.00155v3) section 3 additionally
evaluates around holes and captures closures for resumption. That is outside
this proposal: a diagnostic has no executable value or ownership context.
Provider refresh failures and stale source must still stop the observation.

The [typed replay](../surface/tests/editing/diagnostic-islands/README.md)
keeps one caller and its actual callee together. It checks independent
failures at their original sites and reads the signatures during edits.
The former [scalar observer](research/math-corpus-coverage/experiments.md#localize-independent-surface-return-failures)
recorded `not-run` for a blocked caller. Its
[compiled snapshot comparison](../benchmarks/results/2026-12-11-surface-compiled-edit/README.md)
preserved the reports but missed the threshold for changing the default.
Keep the one-edge boundary. Do not recover a value for a failed expression
or reuse a snapshot after its revision changes.

In the [persistent language server](../benchmarks/results/2026-12-12-editor-publication/README.md),
suppressing unchanged reports cut notifications from nine to one but did
not meet the latency gate. Keep production publication and revalidation
unchanged. Missing import graphs cannot establish independence.

### 6. Core: prove one projection step against the actual Reference machine

[Verified Validation of Lazy Code Motion](https://xavierleroy.org/publi/validation-LCM.pdf)
sections 4.3 and 6 separates matching an instruction from proving the
successor path with its state and observations. Start from the actual checked
frame, not the text spelling: prove local preservation for a resolved unsigned
`lt` and `select.lt` using `Reference.Machine.advance`, exact operand lookup,
the real chosen successor, and unchanged memory and stack. For selection,
include aliasing with the destination and observe the chosen word as well as
the unchanged non-destination slots. Instantiate the bridge at both signed
predicate exports, with swapped edges and swapped selected results as controls.
Keep the shared-call stack join and proof of the full projector separate from
this first step. Do not turn a finite Reference replay into a compiler theorem.

The [first bridge](research/math-corpus-coverage/experiments.md#connect-checked-predicate-sites-to-reference-steps)
proves local successors conditional on exact operand reads.
The [complete inline frames](research/math-corpus-coverage/experiments.md#prove-complete-inline-signed-reference-frames)
prove the selected path, physical exit slots, output read, and memory
agreement for three checked exports. One requires a real shared register
read after distinct branch updates.

The [complete shared value frame](research/math-corpus-coverage/experiments.md#prove-the-generated-shared-signed-reference-frame)
instantiates [`whole_argument_call_exec`](../core/Vive/Core/Reference/WorkerExecution.lean)
on the generated checked wrapper. It proves the ordered actuals, vacant
result restoration, direct return, both retained arguments, all four
unpassed caller slots, and unchanged memory. The seven-slot result includes
two private value copies absent from emitted Core text. Independent controls
distinguish a correct output with one corrupted copy from a correct full
frame. The shared branch now proves both exits of the generated worker,
including preservation of both passed inputs. Consumed inputs, refusals,
effects and native correctness remain outside the theorem.

The [bounded anticipation classifier](../core/tests/integration/loop_plans/ValidateMotion.lean)
separates a terminal bypass, a source-avoiding cycle, a call without a
completion argument and a redefined divide operand. An acyclic diamond
with a shared suffix can establish all-path reach without authorizing
the moved divide. A traversal that runs out of budget establishes neither.
Keep the current placement restriction. Reopen it only for a concrete worker
with an independent observation of the writes and refusals before the
original instruction, not just a proof that the instruction will be reached.

[RealCake](https://drops.dagstuhl.de/storage/00lipics/lipics-vol222-ecoop2022/LIPIcs.ECOOP.2022.1/LIPIcs.ECOOP.2022.1.pdf)
is a different contract: tolerance against real-valued results, not strict IEEE
behavior. For example, splitting `(1+2^-27)*(1-2^-27)-1` at binary64
round-to-nearest yields `+0` with inexact set; a fused operation gives the
exact `-2^-54`. Do not introduce default contraction or fast math. Reopen
only for a named workload, explicit error/flag policy and measured benefit.

## Publication and handoff

Each slice records source and tool revisions, exact commands and exit statuses,
independent expectations, executed profiles and remaining cases. Keep prior
Core, CPU and IEEE results attached to their producing revisions. A native
qualification needs actual native execution. Link the published receipt before
promoting any peer-reported run to independently checked evidence. Check both
Linux and the Windows backing volume before substantial builds on WSL. Publish
narrow commits, then update the owning checkpoint and coordination board.
