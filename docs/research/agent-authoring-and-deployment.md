# Smaller decisions, smaller programs

Research review: 2026-10-26. These are proposed experiments for Surface and its agreed Core boundary. The experiments remain candidates rather than production syntax decisions or new proofs. The bounded scalar [source probe](../../surface/authoring/README.md) and [procedure-sharing experiment](../../surface/CALL_SHARING.md) now have implementation evidence; neither meets the whole-agent or deployment acceptance gates. The [S0 specification](../../surface/spec/SPEC.md) remains the concrete source candidate; the [plan](../../surface/PLAN.md) and [token protocol](../../surface/TOKENS.md) control acceptance.

The most promising direction is to make agents supply the decisions that determine behavior, while the compiler reconstructs routine wiring from checked contracts. Carry those same contracts far enough through compilation to avoid unnecessary representations, duplicated bodies and runtime dependencies. This connects authoring cost with deployment cost without assuming that fewer source tokens automatically produce a smaller binary.

## What can actually be new

The 100-language audit is a starting point, not proof that nobody has tried an idea. Relevant work also lives in research languages, editors, verification systems and compiler infrastructure. The following precedents substantially narrow any novelty claim.

| Prior work | What already exists | Remaining Vive hypothesis |
| --- | --- | --- |
| [Hazel](https://hazel.org/) | Typed holes with meaningful incomplete programs and structured edit actions | Present the unresolved custody, outcome and effect obligations of a hole as compact agent context |
| [JetBrains MPS agent toolkit](https://www.jetbrains.com/help/mps/mps-projectional-agent-toolkit.html) | Agent-facing MCP access to structured models, node construction, validation and build/run tools | Measure a smaller transaction format over ordinary versioned source, with resource-aware admission and bounded context |
| [Unison](https://www.unison-lang.org/docs/the-big-idea/) | Definitions identified by hashes of their syntax trees, with names separate from identity | Bind short-lived editing handles to exact interface revisions without making opaque hashes the everyday source notation |
| [Synquid](https://arxiv.org/abs/1510.08419) | Synthesis guided by polymorphic refinement types | Reconstruct a small admitted class of routine wiring while keeping application choices explicit and compiler work bounded |
| [Granule synthesis](https://granule-project.github.io/synth-tutorial.html) | Program synthesis from linear and graded modal types | Combine resource obligations, edit feedback and cost accounting; resource-aware synthesis itself is not new |
| [Type-constrained generation](https://arxiv.org/abs/2504.09246), [XGrammar](https://arxiv.org/abs/2411.15100) | Type-guided generation and efficient grammar-constrained decoding | Compare provider-supported constraints with a portable checked-edit interface on real Surface tasks |
| [ThinLTO](https://clang.llvm.org/docs/ThinLTO.html), [LLVM function merging](https://llvm.org/docs/MergeFunctions.html) | Summary-based cross-module optimization and merging compatible function bodies | Retain useful Surface/Core contracts before specialization, and allocate code size to the specializations that earn it |

The candidate contribution is the combination and its demonstrated economics: less context, fewer required source decisions, fewer invalid edits, bounded checking and compact native deployments. This review does not establish that the combination is unprecedented. A defensible originality claim needs a narrower mechanism, further literature review and an implementation comparison.

## Experiment A: edit a typed decision

A bounded [body-edit prototype](../../surface/EDITING.md) now validates whole modules and source revisions before atomic publication. It does not yet bind compiler/dependency context or present typed holes/resource duties. The six-task format replay records a modest 6.6% token reduction with explicit exclusions; the whole-agent hypothesis remains open.

Make a function body or expression hole a compiler-supported work item. Its response contains the expected result, usable values, access/custody facts, admitted effects, outstanding terminal duties and a small relevant operation set. The agent proposes a change against that exact context; the compiler validates the transaction before applying it.

Illustrative exchange, **not S0 syntax or an implemented tool schema**:

```text
context h7 @ revision17
  result: Receipt | Refused(Request) | Unknown(Pending)
  owned: request: Request
  operation: submit(take Request)
    -> Applied(Receipt) | Refused(Request) | Unknown(Pending)

edit h7 @ revision17
  call submit(request)
  Applied(receipt): return receipt
  Refused(request): return Refused(request)
  Unknown(pending): return Unknown(pending)
```

The compiler reconstructs branch labels, temporary storage, moves and joins. The agent still chooses `submit` and each result policy. An unknown external outcome preserves its recovery owner; it does not imply retry, rollback or successful cleanup. This small example demonstrates information boundaries, not compression: the entire exchange must be counted against equivalent text and tools.

An admitted transaction must satisfy these conditions:

1. The context revision binds the source snapshot, imported interface contracts, compiler semantics/profile and selected node. A stale edit is rejected or explicitly rechecked against a newly displayed context.
2. Local handles such as `h7` are aliases within that response, not persistent meanings. Persist canonical source and resolvable references; a clean checkout must reproduce the program without chat history or an agent session.
3. Omitted plumbing is filled only by a deterministic, bounded rule that preserves meaning. If two values or policies fit, request an explicit choice. A unique type-correct operation still need not match user intent.
4. Grammar validity, semantic validity and functional correctness are separate. Incomplete programs may be inspected; release artifacts must contain no unresolved holes. Independent tests remain necessary.
5. A rejection names the local failed obligation and the relevant context. Large context has an explicit expansion path, so a short response never silently hides an applicable obligation.

Compare text patches, compact text transactions and structured objects. JSON keys, schemas, revision identifiers, extra calls and short-handle teaching can outweigh the saved source. Prefer whichever format reduces measured task cost; do not require provider-specific token masking for basic use.

## Experiment B: state exceptional choices once

Resource handling repeats two different things: necessary decisions and mechanically implied transfers. Preserve the decisions; factor the repeated transfers through reusable contracts.

For example, a caller that transforms `Applied(receipt)` but forwards `Refused(request)` and `Unknown(pending)` unchanged could state a checked forwarding rule for those two alternatives. The compiler can expand the corresponding branches if the result contracts match exactly. This is a candidate generalization of ordinary error propagation, not permission to discard the pending owner or silently combine distinct outcomes.

An ordinary lexical scope could similarly apply a library's explicitly admitted file-close policy without repeating cleanup on every exit. It cannot choose transaction commit versus abort, invent asynchronous completion, or equate a close attempt with remote acknowledgement. Those remain explicit policy/outcome contracts. Preserve SSH alongside files, locks, cursors, sockets, task handles, GPU submissions and the other [resource profiles](../../surface/RESOURCES.md).

Evaluate both expanded branches and compact forwarding on success, refusal, cancellation, partial initialization and ambiguous external outcomes. Reject the compact form if diagnostics become materially harder, the contract is more expensive to retrieve, or error behavior changes. General phase/instance checking depends on closing the recorded Core source/native gap; the separate formal models are not an implementation shortcut.

## Experiment C: compose through a small dependency graph

Test a source form in which an agent names operations and only the non-obvious connections between them. Infer an edge only when a bounded local rule identifies the unique legal producer with the correct identity, access, lifetime and numeric contract. Two same-typed accounts, buffers or pending requests must not be interchangeable merely because their types match.

Keep evaluation order and external effects explicit; reject cycles or ambiguity outside the admitted control forms. Canonically expand the graph into ordinary Surface/Core operations for inspection and differential tests. Avoid global synthesis that searches an unbounded library to guess a program. Dataflow, point-free composition and structured models are established ideas; the experiment tests whether selective edge inference helps agent edits more than it costs in unfamiliar notation and diagnostics.

A decisive negative result would be that familiar local bindings win on total tokens or correctness. In that case, retain the bindings. There is no value in an unusual grammar solely to claim novelty.

## Where low-level innovation has room

Changing assembly spelling leaves machine instructions unchanged. Changing instruction selection, retained code, data representation and runtime dependencies can matter considerably. The assembler and linker have less semantic information than the frontend unless the compiler deliberately preserves it.

| Layer | Candidate work | Expected leverage and cost to investigate |
| --- | --- | --- |
| Surface/Core contracts | Preserve numeric ranges, access, custody, outcomes and public representation boundaries | High potential to avoid unnecessary checks, copies or adapters; every elimination requires valid premises and a correct translation |
| Generic code generation | Share compatible drop, comparison, codec and task bodies; selectively specialize hot paths | Strong evidence to investigate repeated families; descriptors, indirect calls, lost inlining and cache effects can offset savings |
| Whole-program roots | Attribute retained dependencies to capabilities, exports, registrations and host boundaries | Potentially substantial when retention is accidental; removing required functionality is not an optimization |
| Link and layout | Garbage collection, safe folding, outlining and layout controls where supported | Useful controls, often already available; symbol identity, alignment, security, dynamic loading and unwind behavior constrain transformations |
| Machine code selection | Smaller encodings, register allocation, hot/cold placement and target-specific outlining | Target-dependent gains; additional calls, spills and instruction-cache effects must be measured |
| Alternate bytecode or compressed delivery | Interpret cold code or compress transfer artifacts | Separate high-risk experiment: count decoder/interpreter bytes, startup, RSS, portability, security and lost native throughput |

Our strongest low-level candidate is a contract-aware sharing pipeline. Before duplicating generic bodies, classify the facts each body actually depends on: layout, arithmetic behavior, destructor order, initialized fields, comparator/equality semantics, effects and failure/unwind policy. Share only compatible bodies; retain distinctions that are observable through FFI, addresses, callbacks or diagnostics.

Carry a compact summary through the existing backend and object path where feasible. [LLVM address-significance metadata](https://llvm.org/docs/Extensions.html#sht-llvm-addrsig-section-address-significance-table) already communicates whether symbol identity constrains merging; it is prior art, not a new Vive invention. Unknown host behavior must stay conservative. LLVM function merging also preserves interfaces with wrappers where direct aliasing is unsuitable.

Then select implementations under an explicit budget:

```text
minimize complete deployment bytes
subject to matched behavior, safety and host contracts,
           measured throughput/tail-latency limits,
           cold/incremental compile-time and memory limits
```

This is an optimization objective, not a promise of an exact global solver. Start with deterministic heuristics and bounded candidate sets. Cache by the full relevant contract/toolchain/target identity. Keep expensive profile-guided search optional for release builds; normal checking must remain fast and reproducible. Do not erase proof premises at a boundary and then assert them as native attributes without evidence.

A new executable format, assembler or ISA is not the first implementation priority. An ISA needs hardware support or a VM, and a VM changes the deployment and execution comparison. Standard native targets preserve existing loaders, debuggers, security tooling and interoperability while the higher-leverage sharing hypothesis is tested. No Core backend changes are authorized by this research note; agree them with the Core owners before implementation.

## What the existing numbers do and do not predict

These are historical records from the [size study](../vive/14-size-optimization.md) and [pinned Defra baselines](../vive/15-defra-baselines.md), not new runs:

| Observation | Interpretation |
| --- | --- |
| Native kernel: 13,256 bytes before tuning, 1,848 after; equally tuned Rust control: 1,904 | Much of the dramatic initial reduction was ordinary file-layout overhead. The final 56-byte gap is about 2.9%, not evidence of an application-scale language advantage |
| Synthetic 64-layout family: 1,896-byte shared candidate versus 9,104-byte specialized control | About 79.2% smaller in that experiment; the shared Rust control was already 1,920 bytes. Sharing policy matters, and other languages can adopt it |
| Rust default CLI: 60,249,696 bytes; identified generic families: 10,316,116 executable bytes | Roughly 17.1% of file size is attributed to those families. Even their impossible cost-free total removal would leave about 49.9 MB; real sharing retains bodies/descriptors and may affect other sections |
| Conservative safe-ICF control: zero saved bytes | One linker switch did not solve this build's duplication. It neither proves all linker work useless nor supports promising a large linker-only reduction |

There is no defensible percentage forecast for a feature-equivalent Vive DefraDB deployment yet. The roughly 17.1% calculation is only an accounting ceiling for eliminating those attributed bytes alone, not a bound on all possible optimization. Other sections and dependencies may change; features, contracts and shared costs must remain matched. A smaller disk file also does not establish lower startup time or RSS.

## Experiments in execution order

| Stage | Work and controls | Decision evidence |
| --- | --- | --- |
| S1/S2 | Finish the initial slice's independent semantic cases; implement one scalar Surface-to-Core path, source maps and compact contract queries while broader S1 work continues | Correct outputs and rejection behavior; no claim of general resources or synthesis |
| Early pilot | Compare ordinary text with one admitted alternative at a time on the same six development tasks, APIs and models; A follows the scalar path, B needs executable outcomes/custody, C remains deferred | Full token breakdown, failure-inclusive cost, repairs and check latency; reject mechanisms that only move cost into setup; this pilot is not an S3 pass |
| S3 | Evaluate selected forms on held-out tasks, including resource/concurrency misuse and established-language controls | At least 2x source and whole-task efficiency against idiomatic direct Core is the minimum gate; continue improving beyond it |
| S6 | Prototype a descriptor-shared destructor/comparator family against specialized and shared Rust controls in isolated research fixtures | Semantic oracle, complete bytes, cold/incremental build cost, throughput and retained dependency attribution |
| S7 | Integrate only validated mechanisms into matched complete Defra capability bundles | Full parity, deployment bytes, startup/RSS, throughput and recovery behavior |

Do not multiply isolated savings, count only successful attempts, hide helper code or compare an optimized Vive path against an artificially verbose baseline. Report each workload and model as well as aggregate results. The next deliverable remains executable S1/S2 work, not another syntax freeze or an unsupported claim of worldwide leadership.

## Candidate after the custody pilot: one inspection producer

The current public-inspection pilot separately checks Source in its ordinary
host and approved captured worker. On the successful path it predicts two
same-session provider pairs. A later candidate could let one newly approved
captured producer own whole-source checking, authored-site collection and the
body/context renderer. The collector's second ownership walk and the initial/
final complete provider-interface comparison still remain.

Removing the host pair replaces its independent inspection authority; it is
not merely caching the existing join. Freeze a new producer contract, source
closure, runtime, ordinary-error priority, entry/site association and delivery
format first. Current `context` imports `edit` and `core_interface`, outside the
43-member installation; importing it directly is not already approved. Existing
revision manifests also require complete source texts, not just per-file hashes.

The possible four-to-two observation count is a source-derived hypothesis,
not a measured process count, speedup or token gain. Complete body/context may
exceed the historical 16 KiB worker frame, so qualify bounded lossless delivery
and all setup/retrieval costs separately. Preserve the current pilot, old
captures, opt-out inspection and `--expect`. If the host retains independent
inspection authority, retain its complete check and interface join too.

## Follow-up: validate the translation, not just its endpoints

A Surface program with the wrong meaning can still lower to a perfectly well-typed Core program. Core acceptance therefore cannot replace source-to-Core correctness evidence. Start with independent semantic oracles, generated positive/rejection programs and cross-execution comparisons; retain source mappings and counterexamples. These checks find defects but are not general proofs.

[Alive2's PLDI 2021 study](https://web.ist.utl.pt/nuno.lopes/pubs.php?id=alive2-pldi21) supplies relevant prior art for checking individual compiler transformations through bounded LLVM translation validation. Its loop bounds can miss bugs; the [current project documentation](https://github.com/AliveToolkit/alive2) also excludes inter-procedural transformations. It is not a drop-in validator for Surface-to-Core, resource protocols or the C bridge.

Evaluate such validation later for suitable local LLVM optimizations if that path is used. For the Surface/Core boundary, explore small proved lowering rules in the appropriate formal model separately from the executable checker. Declare semantic assumptions, coverage and solver budgets. A bounded check is not permission to erase a required safety guard beyond its validated scope; optional optimization can fall back, while missing required evidence must reject. This research does not add a solver, LLVM backend or proof dependency to the first executable milestone.
