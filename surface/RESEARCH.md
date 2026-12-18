# Surface research and evidence map

Use this map to trace a design decision to the experiment behind it. For what
a program can use today, start with the [Surface specification](spec/SPEC.md)
and [Core specification](../core/spec/SPEC.md). The [decisions](DECISIONS.md)
record what the project adopted, and the [plan](PLAN.md) describes the work
still proposed.

| Question | Where to start |
| --- | --- |
| Does shorter source reduce the cost of getting a correct program? | [Token criteria and paired results](TOKENS.md), [authoring studies](authoring/README.md) |
| What does a checked edit know about a provider or a caller? | [Editing guide](EDITING.md), [context and provenance studies](#selected-context-and-executable-provenance) |
| Can a value cross a call without a copy? Who owns it on failure? | [Surface–Core interface](CORE_INTERFACE.md), [call transport](#value-use-and-call-transport), [byte views](#borrowed-bytes-and-library-outcomes) |
| Which resource obligations survive cancellation? | [Resource profiles](RESOURCES.md), [operation contracts](../docs/research/async-operation-contracts.md) |
| How does compilation scale? Where does a command spend its time? | [Scaling design](../docs/research/compiler-scaling-design.md), [measured compiler workloads](../benchmarks/results/2026-11-14-linear-compiler/README.md), [historical provider query timings](bench/README.md) |
| How much of a particular application works? | [DefraDB](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/README.md), [FFmpeg](https://github.com/vive-code-lang/vive/blob/b48c52d1534eb903101668aa93a3b3ebf72ef4a5/ports/ffmpeg/README.md), [SQLite statements](https://github.com/vive-code-lang/sqlite), [durable key-value server](../examples/durable-kv/README.md) |

The [cross-layer research index](../docs/research/README.md) lists studies by
topic. The [earlier Surface map](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/RESEARCH.md)
preserves the detailed counts, review dispositions and open questions as of
that revision.

## Source hierarchy

To trace a requirement, start at the [project brief](../docs/project-brief.txt)
and look up its REQ ID in the [requirements](../docs/vive/05-requirements.md)
or [JSON ledger](../docs/vive/data/requirements.json). For the motivation
behind an individual mechanism, follow its PRO or CON ID from the
[advantages](../docs/vive/MASTER_PROS.md) or [limitations](../docs/vive/MASTER_CONS.md)
to its [design disposition](../docs/vive/design-coverage.md) and
[machine record](../docs/vive/data/design-coverage.json). The
[100-language audit](../docs/vive/02-language-audit.md) and its
[coverage ledger](../docs/vive/data/coverage.json) identify the original sources.

Use the [first-principles review](../docs/vive/17-first-principles.md) and
[G0–G6 criteria](../docs/vive/data/first-principles-gates.json) to see which
[architecture choices](../docs/vive/04-architecture.md) were reopened. The
[recovered design](../docs/vive/20-vive-2-design.md) leads to the
[feature ledger](FEATURES.md). Read the [syntax guide](SYNTAX.md) for
forms the current compiler accepts.
The [original evaluation](../docs/vive/11-evaluation.md) and
[roadmap](../docs/vive/13-roadmap.md) explain the B001–B017 experiments in
their historical context.

## Early syntax experiments

The [original design](../docs/vive/20-vive-2-design.md#values-outcomes-and-responsibility)
sketched two interfaces. Submitting a request could leave the caller
with a receipt, the refused request, or a pending operation. Choosing
an index could return the facts justifying its order or the capacity
needed to retry. Both examples ask what the caller owns after each
outcome. See [the current rules for exits](spec/SPEC.md#vc-003) for
how to express that today.

After acquiring a resource, a caller must account for it even if the
next operation fails. The [resource profiles](RESOURCES.md) distinguish
cleanup the compiler can infer from decisions the author must make,
such as whether to retry a request.

To compare two spellings, use the [authoring protocol](TOKENS.md).
Give both authors the same API information and require the same
observable behavior on each exit. Count the work needed to get the
whole program accepted.

The identifiers below tie older experiments to a design question.
SX-01 through SX-06 came from the original proposal. SX-07 through
SX-10 followed a joint review of Surface and Core. The links lead to
the corresponding rules in the current specification.

| ID | Design question | What to compare |
| --- | --- | --- |
| SX-01 | How should [access modes](spec/SPEC.md#vc-005) distinguish viewing, editing and taking? | Explicit words, symbols and local inference. Count tokens and check aliasing and move errors. |
| SX-02 | Where should a [numeric domain](spec/SPEC.md#vc-001) require an explicit physical layout? | Inference, overflow, conversions and the layout visible to a codec or foreign caller. |
| SX-03 | Can [result alternatives](spec/SPEC.md#vc-003) carry each outstanding obligation directly? | Exhaustive handling, cleanup and propagation on success, refusal and uncertain completion. |
| SX-04 | Which [task observations](spec/SPEC.md#vc-008) can outlive a helper inside a lexical scope? | Collection storage, scope escape, dropped observations and ownership of unfinished jobs. |
| SX-05 | When must a caller join or recover a task result? | Cancellation and early exit with an unobserved result that owns a resource. |
| SX-06 | Can one [mutable traversal](spec/SPEC.md#vc-014) express disjoint loans? | Overlap, escaping references, logical indices, uneven chunks and refused spawns. |
| SX-07 | Which [control-flow details](spec/SPEC.md#vc-002) can the frontend infer? | Evaluation order, joins, loops, recursive calls, error edges and source locations. |
| SX-08 | How do [records, sums and wrappers](spec/SPEC.md#vc-007) carry resources? | Cleanup of active fields, partial initialization, failed insertion and private types. |
| SX-09 | Which facts belong in a [public signature](spec/SPEC.md#vc-012)? | Dependencies, mobility and outcomes needed by callers, plus the cost of retrieving them. |
| SX-10 | How does [lowering](spec/SPEC.md#vc-015) preserve evidence for an optimization? | Which subject a fact covers, what invalidates it, and which native attributes remain justified. |

## Evidence that must not be overstated

Read a result at the boundary its authors tested. Three examples illustrate
how to choose the right record.

- **Arithmetic.** The [domain frontend](../docs/vive/18-domain-frontend.md)
  tested guards in the root Python numeric control. Its [report](../docs/vive/results/domain-frontend.json)
  counts native checks, sampled traps and Wasm cases. For the Surface-to-Core
  path, use the [scalar conformance result](../docs/spec/results/surface-scalar.json)
  and the [independent test workflow](TESTING.md).
- **Proofs.** The [Lean specification](../proofs/lean/README.md) links each
  paired language contract to its proof or open obligations. Run `make proof`
  to check the compiler theorems and certify the example programs. The
  [earlier proof report](../docs/vive/19-lean-core.md) records the interval
  model and the two-stack machine with unbounded lists.
  The [Core design](../core/DESIGN.md)
  names the machine, operations and assumptions covered by the compiler's
  theorems. The [latch study](tests/count-iteration/latch/RESEARCH.md) shows
  how to connect a local proof to an implementation claim. Its two arithmetic
  lemmas have specific premises. The [compiler result](../docs/research/results/surface-for-latch/summary.json)
  records the resulting guard removals in the tested products.
- **Deployment.** The [size experiments](../docs/vive/14-size-optimization.md)
  measure kernels and body sharing. The [database baselines](../docs/vive/15-defra-baselines.md)
  record builds with different features. For a matched helper, trace the
  [ordering pilot](../core/bench/defradb-ordering/README.md) to the
  [direct-host integration](../core/bench/defradb-ordering/integration/direct/README.md).
  The latter records behavior and allocation observations on original host
  data. Assess whole-database coverage against the
  [DefraDB design study](../docs/vive/19-defradb-language-design.md) and
  [substitution plan](../docs/vive/research/defradb-substitution.md).

## Borrowed bytes and library outcomes

The [AV1 packet study](../docs/research/borrowed-byte-calls.md) follows a
borrowed view from a caller to the header parser and through the FFmpeg
receiver. Its mutation cases exercise the error paths and guarded windows.
The [header cost study](tests/libraries/borrowed-bytes/av1/costs/README.md)
compares products with the same contract. The
[batch experiment](tests/libraries/borrowed-bytes/av1/batch/README.md)
measures five exports in one request. To use that feature, follow the
[export guide](tests/export-groups/README.md) and
[readonly group cases](tests/export-groups/views/README.md). The
[original corpus plan](tests/export-groups/PLAN.md) records what was specified
before the command was implemented.

## Value use and call transport

A source-level borrow describes which place the callee can access and for
how long. How the native backend passes that value is a separate question.
The [joint study](../docs/research/value-use-and-call-transport.md) compares
policies for snapshots, places and references. The
[object model controls](../docs/research/object-model-controls.md) and
[review](../docs/research/results/object-model/review.json) identify the
cases that distinguish those policies. For how a procedure expresses a
contract, see the [Core examples](../core/examples/README.md). The
[direction review](../docs/research/fable-direction-review.md) and
[follow-up](../docs/research/fable-second-review.md) explain why shared call
planning was investigated.

<a id="host-policy-authoring-measure-the-boundary-ceremony"></a>

## What a shorter ordering client costs

The initial ordering study counted two complete UTF-8 files with tiktoken
0.12.0. Its [Surface client](https://github.com/vive-code-lang/vive/blob/871d511da16cdbb4324d32387585447828d2b322/surface/tests/host-ordering/algorithm/source.vive)
included six prototypes. Its [Core provider](https://github.com/vive-code-lang/vive/blob/c642f77a8de9e3138e9112d0a645eae759f83959/surface/tests/host-ordering/algorithm/provider.vive)
implemented the six accessors. The [first 36 cases](tests/host-ordering/algorithm/CONTRACT.md#development-implementation)
tested the policy on fixed inputs.

| Initial component | `cl100k_base` tokens | `o200k_base` tokens |
| --- | ---: | ---: |
| Surface client | 529 | 538 |
| Core provider, including its import statement | 489 | 490 |

The provider count covers its own file. The [accounting protocol](tests/host-ordering/algorithm/COSTS.md)
charges each treatment for the imported host implementation as well. In the
[later six-form comparison](tests/host-ordering/algorithm/ablation/README.md),
the shortest client used 305 `o200k_base` tokens. Counting all files needed
for the paired policy and count operation gave 1,558 tokens in Surface and
1,471 in direct Core. The [raw counts](../docs/research/results/host-ordering-ablation/source-tokens.json)
identify the files in each total. To measure discovery, tool calls and repairs
as well, use the [agent task protocol](TOKENS.md).

## Selected context and executable provenance

The [custody cases](tests/context/custody/README.md) describe who holds each
resource at an edit site. The [qualification](../docs/research/results/surface-custody-context/summary.json)
includes a stale model that incorrectly reported an empty set of duties.
The [provenance study](../docs/research/checked-context-provenance.md)
explains why identifying the compiler that produced a reply takes more than
reading the current source files. See the [context fixtures](tests/context/README.md)
for the checked queries.

### Authored origins through elaboration

When a transformation introduces a new binding, the editor needs a way to
relate it to the authored name and scope. The
[origin review](../docs/research/authored-origin-correspondence.md) compares
Rust MIR, MLIR and Clang. Follow the [original controls](tests/context/scope-origins/PLAN.md)
to their [results](tests/context/scope-origins/README.md) for the tested mapping.

<a id="bend-2-intent-evidence-and-erased-execution"></a>

## Bend 2 and proof erasure

The [Bend 2 study](../docs/research/bend-2-source-study.md) pins revision
`9d514f3b` and compares checker decisions with native and JavaScript
behavior. Some proofs disappeared from generated C. One accepted array
exposed a difference between its mathematical and native representations.
For Vive's own failure-scope behavior, read the
[Surface qualification](../docs/research/results/surface-count-scopes/runtime-summary.json).

<a id="nuclei-operation-contracts-and-optional-execution"></a>

## Nuclei and cancellation

The [Nuclei study](../docs/research/async-operation-contracts.md) follows an
abandoned I/O operation through task cancellation, device completion and
buffer reuse at revision `690c9376`. Each event answers a different question
about who can access the buffer. The earlier
[SSH](../docs/vive/07-resources-and-ssh.md) and
[parallelism](../docs/vive/08-parallelism.md) studies describe the motivating
operations. Use the [resource ledger](RESOURCES.md) for Vive's coverage.

## Agent generation and optimization follow-up

For typed completion, compare [type-constrained generation](https://arxiv.org/abs/2504.09246)
with the [Vive editor](../editors/vive/README.md). For syntax constraints,
see [XGrammar](https://arxiv.org/abs/2411.15100). For compiler phase design,
see the [Swift compiler architecture](https://www.swift.org/documentation/swift-compiler/).
The [authoring and deployment review](../docs/research/agent-authoring-and-deployment.md)
sets out experiments motivated by these kinds of techniques. Its
[translation-validation follow-up](../docs/research/agent-authoring-and-deployment.md#follow-up-validate-the-translation-not-just-its-endpoints)
explains the difference between observing correct outputs on a finite set of
inputs and checking that a transformation preserves behavior.

## How to resume

1. Start at [STATE.md](STATE.md) and [PROGRESS.json](PROGRESS.json) for the
   open question. Use the [history index](history/README.md) to recover a
   retired field.
2. Find the feature or resource ID, the decision that sets its scope and
   the nearest independent fixture. Write down the observation that would
   distinguish the proposed change from current behavior.
3. Record the inputs, expectations, producing revisions, command, result and
   limitations in the owning study. Follow the [artifact guide](../docs/artifacts/README.md)
   for raw observations, including failed attempts.
4. When a result changes supported behavior, update the [paired specs](../docs/spec/README.md)
   and the guide that teaches it. Link the study from this map when it answers
   a new reader question. Follow the [documentation standards](../docs/documentation.md)
   when the next change supersedes a result.
