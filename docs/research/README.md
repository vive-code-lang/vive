# Vive research

Use this collection to trace a language or compiler decision back to its question, alternatives and evidence. For the rule that applies to a program today, start with the [Surface specification](../../surface/spec/SPEC.md) or the [Core specification](../../core/spec/SPEC.md). For work in progress, use the [Surface plan](../../surface/PLAN.md) or the [Core plan](../../core/PLAN.md).

## Follow a decision

The [type system RFCs](type-system-rfcs.md) pair each original proposal with the behavior that shipped. For example, RFC 04 asks how a server can prevent an early acknowledgement. The [journal implementation](../../examples/durable-kv/journal/journal.vive) issues a receipt after writing and syncing. The [proof](../../core/Vive/Examples/DurableKV/Journal.lean) follows the reported writes and sync on the same file. Persistence depends on what the provider and filesystem actually do. The [qualification report](../../benchmarks/results/2026-12-02-formal/README.md) identifies the programs, compiler revisions and machines that were checked.

Read the studies below at their recorded revisions. A source review can explain a mechanism. A replay shows what happened on the selected inputs. A theorem states a property under its premises. For a new program, [inspect its own proof coverage](../../core/design/checked-declarations.md#check-proof-coverage). For a new performance comparison, start with the [benchmark suite](../../benchmarks/README.md).

## Compiler, optimizer and native code

- [What to borrow from Rattle](rattle.md): independent source observations, per-exit proof evidence and limits on optimization claims.

To inspect a decision in your checkout, use the [optimizer workflow](../../core/tools/optimizer.md). For a package with both languages, follow the [package guide](../../core/design/packages.md).

| Question | Studies |
| --- | --- |
| How do Surface and Core call each other? | [Mixed packages](surface-core-interop.md) follows a UTF-8 example from the original design to separately compiled callers. |
| When can an agent help construct a proof? | [AI-assisted verification](ai-assisted-verification.md) proposes witnesses that an independent checker can validate. The [math corpus study](math-corpus-coverage/README.md) links the source reviews, proposed experiments and completed replays. |
| How does the compiler decide which loop to emit? | The [compiler design review](core-compiler-design-review.md) traces a CRC loop. The [optimization policy](optimization-policy.md) explains how legality, cost and library guarantees enter the choice. |
| What makes a build expensive or fragile? | [Compiler scaling](compiler-scaling-design.md) examines memory growth. [Generated control depth](generated-control-depth.md) traces a downstream parser failure. [Embedded inputs](embedded-build-inputs/README.md) reproduces a missed rebuild after an include changed. |
| What belongs in a native adapter? | [Native code ownership](native-code-boundary.md) follows byte operations, codec APIs, file descriptors and independent test oracles across the boundary. |
| Can several exports share code? | [Cross-root sharing](cross-root-native-sharing.md) compares separate exports with link-time optimization. [Library layout](native-library-layout.md) measures how linker placement affects delivered bytes. |

## Language values, storage and ownership

For everyday use, see [Surface resource handling](../../surface/RESOURCES.md) and the [Core library](../../core/std/README.md). For the underlying judgments, see [Core typing](../../core/design/explicit-typing.md).

| Question | Studies |
| --- | --- |
| What does a caller pass when it reads or moves a value? | [Value use and call transport](value-use-and-call-transport.md) develops the design. [Read policies](read-contract-controls.md), [pinning and duties](pinning-and-duty-controls.md) and [object-model controls](object-model-controls.md) test where the alternatives produce different observations. |
| Where can checked arithmetic refuse? | [Conversion operands](domain-conversion-operands.md) explains which domain checks the intermediate expression. [Operation constants](operation-constants-and-value-bounds.md) traces a lowering defect exposed by a large literal. [Full-word arithmetic](full-word-checked-arithmetic.md) and [signed domains](signed-domain-admission.md) record the early proposals. |
| How can a library lend data without giving up ownership? | [Word spans](readonly-word-spans.md) follows a read-only input into an export. [Resident word loans](resident-word-loans.md) follows one element borrowed from its parent. [Byte windows](byte-window-resource-boundary-2026-10-30/README.md) examines which bounds the library establishes. |
| Which borrowed inputs can joined workers share? | The October 30 source reviews trace [incoming word spans](incoming-word-spans-2026-10-30/README.md), [scalar references and slices](incoming-scalar-views-2026-10-30/README.md) and [generic readers](generic-joined-views-2026-10-30/README.md). |
| Who owns a resource inside a returned variant? | [Stored outcomes](stored-resource-outcomes.md) compares library and inline representations. The [payload correction](stored-payload-guard-correction.md) identifies the match that checks the selected scalar field. [Consuming call inputs](owning-variant-call-inputs.md) records a caller that the inspected compiler refused. |

## Operations, resources and host boundaries

For current interfaces, see the [Core resource](../../core/std/resource.md), [OS](../../core/std/os.md) and [synchronization](../../core/std/sync.md) guides.

| Question | Studies |
| --- | --- |
| Who has access to a buffer while an operation is pending? | The [async design](async-operation-contracts.md) motivates the [owned-read histories](operation-contracts.md). The [source boundary](operation-source-boundary.md) and [operation composition](operation-composition.md) trace the duties through one private caller and its handlers. |
| What can a caller know after an interrupted write or cancelled query? | [Write progress](write-progress-and-terminal-custody.md) distinguishes a known prefix from an uncertain write. [Query cancellation](query-cancellation-ownership.md) follows the process responsible for settling a child. |
| How does Vive read data owned by another library? | [Borrowed bytes](borrowed-byte-calls.md) follows FFmpeg packets. [Host ordering](host-ordering-contracts.md) follows DefraDB records. [Host declaration identity](host-kind-metadata.md) explains how the compiler recognizes a host record with the same fields as an ordinary record. |

## Source studies and agent workflows

For current editing commands, use the [Surface editing guide](../../surface/EDITING.md). The [Surface research map](../../surface/RESEARCH.md) links experiments specific to that frontend.

| Question | Studies |
| --- | --- |
| Which source facts should an editor return? | [Authored origins](authored-origin-correspondence.md) traces locations through elaboration. [Checked context](checked-context-provenance.md) examines which inputs produced a reply. [Projection catalogs](checked-projection-catalogs.md) measures the cost of sharing repeated facts. |
| When can a tool reuse a previous result? | [Trusted installations](trusted-tool-installations.md) and [qualification dependencies](qualification-footprints.md) review tool selection and invalidation. The N07 study has a [frozen protocol](n07-guard-comparison.md), [measurements](results/n07-guard-comparison/README.md) and [replay guide](qualification_guard/README.md) for repeated input checks. |
| Do smaller edits save work on a complete task? | [Agent authoring and deployment](agent-authoring-and-deployment.md) separates edit size from program size. [Schema maintenance](staged-schema-maintenance.md) proposes a task with observable write, sync and close operations. |
| Which ideas informed the design? | The [Bend 2 source review](bend-2-source-study.md) examines the checker and runtime. The [first Fable review](fable-direction-review.md), [binding study](lean-surface-contract-derivation.md) and [resumed review](fable-second-review.md) document the recommendations and their corrections. [Deferred research](future.md) records when to revisit live updates. |

## Retained research and evidence

The [original feasibility atlas](../vive/index.md) covers the [100-language audit](../vive/02-language-audit.md), [first principles](../vive/17-first-principles.md), [architecture](../vive/04-architecture.md) and [recovered Surface/Core design](../vive/20-vive-2-design.md). Start with the relevant original study if you need its inputs or assumptions.

| Collection | Original studies |
| --- | --- |
| Resources and concurrency | [Resource and SSH fixtures](../vive/07-resources-and-ssh.md) · [Parallelism](../vive/08-parallelism.md) |
| Binary size and deployment | [Size experiments](../vive/14-size-optimization.md) · [Deployment](../vive/09-deployment-and-size.md) · [Evaluation protocols](../vive/11-evaluation.md) |
| Applications | [DefraDB investigation](../vive/research/defradb-2026-10-25/README.md) · [Substitution study](../vive/research/defradb-substitution.md) |
| Formal models | [Independent Lean machine](../vive/19-lean-core.md) · [Core design and guarantees](../../core/DESIGN.md) |

For a missing payload, follow the [artifact restoration guide](../artifacts/README.md#restore-evidence) from the study's recorded group. When adding a cross-layer study, link it under the question it answers, identify the revision and observation, and link the guide that owns any resulting behavior. Follow the [documentation standard](../documentation.md) for changes to that guide.
