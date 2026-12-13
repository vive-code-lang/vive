# Surface and Core implementation plan

Use this plan when a source-level change needs a corresponding Core behavior or a joint experiment. The [Surface plan](../surface/PLAN.md) and [Core plan](../core/PLAN.md) track work inside each layer. The [interface guide](../surface/CORE_INTERFACE.md) describes what crosses between them. For a supported language rule, consult the [paired references](spec/README.md).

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

The [independent return observer](research/math-corpus-coverage/experiments.md#localize-independent-surface-return-failures)
reports one ordinary failure per closed return. The [local-call extension](research/math-corpus-coverage/experiments.md#distinguish-one-blocked-local-caller)
preserves the actual leaf and records `not-run` for a blocked caller.
The [parsed snapshot comparison](../surface/tests/editing/diagnostic-islands/README.md#reuse-one-parsed-module)
retains the original declarations for one observation. It compares complete
reports, including source coordinates, with the masking observer. This
removes repeated parsing, not repeated checking. The [compiled edit and repair](../benchmarks/results/2026-12-11-surface-compiled-edit/README.md)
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
