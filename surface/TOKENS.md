# Surface token-efficiency target

Read the two required metrics first. The later sections retain individual studies and their limits; none substitutes for the whole-task acceptance gate.

Owner requirement: Surface must target **at least 2x token efficiency versus equivalent direct Core authoring**, while preserving guarantees and useful execution performance. This is the minimum acceptance gate, not a stopping point: continue reducing total agent work beyond it. The first [six-task source probe](authoring/README.md) records a median Surface/Core ratio of 0.670, below the required efficiency floor. Its controls are historical. The later [model-driven development pilot](authoring/agent-pilot/README.md), with stronger Core teaching, records median source/model ratios of 0.754/0.517 and a model ratio of totals of 0.584. All twelve first submissions pass, so repair cost is not exercised. Neither public development sample passes the minimum gates; the broader held-out whole-task gate remains unrun.

The [production lift study](../benchmarks/results/2026-11-16-surface-lift/README.md) counts 113 shipped procedures with `o200k_base`. The bodies use 4,014 tokens in Surface and 6,233 in Core. Counting both the unchanged physical frames and the body markers gives 6,753 versus 8,585. The complete containing files use 188,974 versus 190,806. Ten short procedures grew, by one to eight tokens each. The repeated frame, result spelling and `Word(...)` around byte loads are concrete targets for authoring experiments. These are source counts. Whole-task cost needs an independent authoring trial.

## Two measurements, both required

For the same independently specified task, define efficiency as `Core tokens / Surface tokens`. A ratio of 2 means the Surface treatment uses half the tokens; larger ratios are better. Publish both of these measurements; success on one does not establish the other:

| Metric | What is counted | Target |
| --- | --- | --- |
| Matched source | Canonical agent-authored source and task-specific declarations/adapters needed for the same behavior | Minimum gate: median Surface/Core token ratio at most 0.50 across a preregistered corpus; report every task and family |
| Complete agent task | Input/context retrieval, teaching/schema material, generated source, tool envelopes/results, diagnostics, repairs and regression iterations | Minimum gate: median ratio at most 0.50 on tasks reaching the same independent acceptance criteria, plus failure-inclusive accounting below |

This adds a Core comparison. It does not replace the existing requirement to compare successful whole tasks with suitable established-language baselines. REQ-002's provisional 0.80 hurdle against those baselines remains a separate measure. No result against Core establishes a 2x advantage over Rust, C++, Python or Mojo.

## Going beyond the minimum

A 2x result opens the next optimization cycle; it does not complete the product objective. Keep lowering source, retrieved context, tool output and repair cost while preserving success, safety, compilation and execution guardrails. Report the observed frontier rather than inventing a universal 3x, 5x or 10x forecast before measurements. The floor applies to preregistered aggregate acceptance; report family regressions and tails explicitly rather than suggesting every individual task saves half.

Measure the sources of improvement separately: inferred local declarations and custody, checked cleanup/task lowering, compact closed API summaries, precise diagnostics, reusable typed libraries and revision-checked semantic edits. Run ablations before crediting a mechanism. Do not multiply isolated gains as if they were independent.

For whole tasks, also publish `sum(tokens for all attempts) / accepted tasks` for each treatment, counting failures and timeouts at their actual consumed budgets. Zero accepted tasks is a failed treatment, never zero cost. Its Surface/Core ratio must also be at most 0.50 for the minimum gate, alongside the preregistered success/non-inferiority criteria. Retain per-task paired results and raw totals so different success sets cannot conceal regressions.

The existing 0.80 established-language hurdle is an initial research screen, not the definition of worldwide leadership. Claims against Rust, C++, Python or Mojo require their own strong, idiomatic, tool-assisted controls, task-family coverage and repeated measurements. A Core-only win cannot establish those claims.

## Fair Core baseline

Use idiomatic valid Core at a pinned revision, reviewed for avoidable verbosity. Allow Core its normal procedures, imports, named frames and libraries. Do not compare Surface library calls against deliberately inlined Core algorithms, unrolled control flow or generated debug output. Both sides must have equivalent API/library access and identical behavior, error outcomes, ownership duties, concurrency limits and target capabilities.

Include task-specific glue on whichever side needs it. Publish shared helper implementations and interface sizes. Report cold-start teaching/setup costs and repeated-use costs separately, with an explicit amortization count; never hide setup behind an unlimited reuse assumption. An adapter may expose data but must not precompute the algorithm being compared.

Generated Core is a useful lowering artifact, not the direct-Core authoring baseline. Count it in compile/debug/context costs when it is produced, inspected or returned to the model. Do not claim agent-token savings solely from expansion into a verbose generated artifact the agent never needed to write.

### Screen setup costs before another experiment

When both treatments have the same one-time setup cost `B`, and each matched
client costs `S` Surface tokens or `C` Core tokens, the minimum source gate is
`2(B + nS) <= B + nC`, or `n(C - 2S) >= B`. If `C <= 2S` and `B > 0`, sharing
that setup across more otherwise unchanged clients cannot reach the target.
For distinct clients with the same common setup, the corresponding condition is
`sum(C_i - 2S_i) >= B`. Count each treatment's actual imports and helper costs;
unequal setup requires its own ledger rather than this simplified formula.

The [qualified two-getter diagnostic](tests/projection-catalog/accounting/README.md)
has `S = 157/159` and `C = 251/252` on its two tokenizers: `C - 2S` is negative
in both. Repetition cannot repair that source-level shortfall. This is a cheap
design screen, not an amortized measurement or a whole-agent result. Next
mechanisms must remove more actual body/contract work or reduce necessary
context, with equally factored Core controls and independent behavior checks.
Passing the inequality still requires real distinct tasks and the complete
failure-inclusive agent gate; do not multiply one small task into acceptance.

The [complete owner/count diagnostic](authoring/count-resource/accounting/RESULTS.md)
is independently recounted at548/549 Surface root tokens versus700/701 compact
Core. With the shared provider,803/804 versus955/956; full observer/semantic
sidecar/SDK rows dilute the gain further. Its C−2S margin is−396/−397, so no
unchanged repetition reaches2×. Qualification infrastructure is separately
disclosed, and the static nominal/refinement difference prevents treating this
finite guarded-word diagnostic as matched-guarantee acceptance. Keep this
negative evidence when selecting the next body-composition/context experiment.

### Equal-factoring writer screen

The [shared-contract study](authoring/public-owning-contracts/FINDINGS.md) gives
both layers one policy spine and two literal retry/discard wrappers. Its six-
treatment behavior matrix passes 465 expected statuses, with reused histories,
new policy decisions and scripted score controls separately attributed. This is
finite behavior evidence; static-contract and ordinary-edit parity remain open.

Unique authored Source is 1,144/1,147 tokens versus Core 1,259/1,271. A disclosed
comment-only-line removal view gives Core 1,141/1,152: essentially equal to Source.
The common provider adds 847/850 tokens to each treatment; cold-client and
uncached totals are separate. No minimum 2x or complete agent gain is established.

Do not improve the comparison by duplicating Core policy bodies. Inspect existing
shared package declarations for reusable physical facts, preserving explicit
Source domains, finalizers, authority and error/settlement policy. Even removing
the entire Source contract would not reach the source target on this screen.
The two real task metrics and their preregistered aggregate gates still govern
acceptance; this diagnostic does not replace them.

## What Surface should remove

| Repeated work in low-level authoring | Surface design direction | Information that must survive |
| --- | --- | --- |
| Instruction temporaries, labels and jump plumbing | Structured expressions, branches, loops and binding inference | Evaluation order, failure edges and source mappings |
| Repeated physical slot/frame descriptions | Named values, closed API summaries and inferred internal partitions | Liveness, visibility, layout constraints and the exact arguments passed |
| Repeating routine moves and state transitions | Infer unambiguous local custody; state boundary access once | Every owner's custody on each outcome, including refusal and cancellation |
| Handwritten cleanup on many exits | Checked resource scopes and library-declared terminal policies | Required cleanup, error handling, dependent lifetimes and pending recovery owners |
| Spelling task capture/split/join mechanics repeatedly | Scoped tasks and admitted traversal abstractions | Disjoint editable footprints, borrow lifetime, child responsibility and result recovery |
| Repeated machine-width choices | Semantic domains and boundary-supplied representation | Arithmetic failures, precision, codec/ABI requirements and inspectable layout |
| Full-library context for a small edit | Bounded API retrieval and dependency-aware diagnostics | Relevant public contracts, stable symbols and revision validity |

Shorter notation earns no exemption from safety or behavior. Private inference must not move required exported facts into hidden global state. A necessary public contract is not bloat merely because it consumes tokens.

## Per-feature bloat review

For each proposed Surface feature, record its common agent task, the repeated work it removes, existing mechanisms that could express it, its canonical spelling/API, compiler/checking cost, runtime dependencies, diagnostic cost and independent acceptance cases. Prefer one composable mechanism over a new keyword or type family per resource. Reject redundant aliases and layers that exist only to make the language look novel.

Infer routine details locally. Keep explicit annotations where they establish a public semantic, ownership, escape, capability or physical boundary. A feature with a new runtime root, unbounded inference/search, excessive specialization or large contextual schema needs measured justification. Erase static scope/ownership evidence only where running behavior cannot observe it; retain necessary cleanup discriminators and genuine synchronization.

Recovered features and guarantees in [FEATURES.md](FEATURES.md) may not silently disappear to meet a token threshold. Simplify their expression and placement, preserve their acceptance cases, and record any proposed semantic tradeoff explicitly.

## Study protocol

The [acceptance preparation](authoring/acceptance/README.md) separates registration,
capability readiness and failure-inclusive arithmetic from the historical pilot.
Its accountant has synthetic regression controls; no held-out cohort or language
acceptance result is implied. Freeze actual tasks, models and independent graders
using the [registration protocol](authoring/acceptance/REGISTRATION.md) before any
acceptance requests.

Start with a six-task development pilot. Before the held-out run, freeze 24 independent tasks across scalar/domain work, records/owned collections, resource protocols, concurrent work, foreign/query integration and maintenance. Include successful programs and repairs of invalid programs. Cover multiple resource profiles and both ordinary and failure/cancellation paths.

Use at least two pinned model configurations and their named, versioned tokenizers. Record exact prompts, API summaries, tools, settings, dates, repetitions, run ordering and the Git revisions of independent tests. Keep task selection and budgets independent of which notation wins. Preserve the familiar/compact/structured authoring comparison over the same semantics.

Count model tokens rather than characters, whitespace tokens or lexer tokens. Report input/output, cached/uncached and provider-reported usage separately; hidden reasoning is counted only when observable. Report costs in money only where known. Count automatic rewrites as repair. Distinguish first parse success, first semantic success, first independent-test success and eventual success.

Report per-task and per-family distributions, paired ratios, medians and uncertainty intervals. Failed or timed-out tasks remain visible with their consumed tokens and fixed budgets; do not drop them to improve a successful-only ratio. Publish any successful-pair analysis alongside the full cohort and its success rates. Do not average per-task ratios into an unexplained headline.

Predeclare success/non-inferiority criteria and uncertainty reporting before the held-out run. A lower success rate or reduced guarantee coverage cannot buy a token-efficiency pass. Preserve the full cohort and record which delivered capabilities each result covers.

Use cold-start and repeated-use conditions. Include long edits, unfamiliar APIs, public contract changes, token/context limits, cancellation and resource misuse. A source-size win that disappears after teaching, diagnostics or repairs does not pass the whole-task target.

The [PCM24 authoring pilot](../ports/ffmpeg/authoring/README.md) is a reusable development workload with retained first submissions and independent packet checks. It records one C11 and one direct-Core submission before test feedback, plus a later Core version using newly added packed layouts. The later version measures that representation change with results available; it is not another blind submission. This pilot has no Surface implementation or complete agent-token accounting and does not establish S3 acceptance. Use fresh tasks for the held-out Surface study rather than treating these published checks as unseen tests.

The [PNG Paeth pilot](../ports/ffmpeg/authoring/paeth/README.md) adds a second frozen, one-operation comparison. Both first submissions compiled and passed the row and predictor checks without repairs. C11 used 275 `o200k_base` source tokens and Core used 358; the corresponding `cl100k_base` counts were 272 and 352. These are source counts and two authors' reported experience, not complete model-token costs or a Surface result. The frozen submissions and published tests are development evidence for designing fresh held-out tasks.

The [read-only access spelling comparison](tests/libraries/borrowed-bytes/syntax/README.md)
counts eight reused development module sets at `a072a871`. Deriving access from
an explicit builtin type would save twelve of 370 source tokens (3.24%) in both
measured tokenizers. Sixteen current CLI checks confirm the old admission
boundary; the proposed spelling remains unimplemented. This small Surface-only
comparison does not count Core authoring or whole-agent work and passes no
minimum-efficiency gate. Keep larger semantic/task-completion improvements ahead
of punctuation savings.

## Runtime and compile-time guardrails

The [private operation forwarding diagnostic](authoring/operations/README.md)
qualifies one actual Surface client against a concise independent Core control.
The client uses 12 versus 68 tokens on both pinned tokenizers, but charging the
shared provider leaves only about 4% fewer tokens. This isolated declaration
does not satisfy the aggregate source or whole-agent gate. Continue with a
complete lifecycle client and charge provider discovery, branch handling,
scaffolding and repairs before drawing a broader conclusion.

Pair token measurements with Core acceptance, independent behavior tests, source-to-Core traceability, cold/incremental compile CPU/RSS, required runtime roots and complete-call performance. Match algorithms, safety checks and actual host data. Infer or synthesize ceremony; do not remove work, checks, failures or capabilities needed by the comparison.

A 2x token result does not establish faster machine code. A source abstraction that adds dispatch, allocation, copies or a mandatory scheduler must disclose those costs and pass its workload gate. A faster prepared-input kernel does not establish faster first calls or complete applications.

Production syntax selection requires S3/G2 evidence. The target remains open until the study runs. See [syntax candidates](SYNTAX.md), the [implementation plan](PLAN.md) and [existing evaluation protocol](../docs/vive/11-evaluation.md).

## First resource source diagnostic

The [explicit owner client](authoring/resources/README.md) currently uses460
source tokens including its132-token forwarding adapter, versus427/431 for the
hand-Core control. This one-task diagnostic misses the minimum target. It is
qualified only for the unchanged thirteen bounded cases: the old Core control
does not enforce every Surface boundary guard. Whole-agent cost and general
public-contract equivalence remain unmeasured. Preserve this negative evidence
while simplifying repeated contracts and ordinary finalization; do not treat
verbose generated Core as the baseline or hide adapter/setup costs.

## Private policy-helper cost

The complete helper-based owner client uses **368 tokens** on both pinned
tokenizers, versus **329** for the direct explicit client: **11.9% more cold
source**. Both preserve the same thirteen-case oracle, including the helper trap
while an owner is live. The helper form is useful composition, but it is not a
token reduction for this single task. Against the hand-Core control its ratios
are 0.862/0.854, still above the required 0.50. Including the shared provider
gives 630 versus 689/693 tokens, with the original finite-case/guard caveats.

[Retained counts](../docs/spec/results/surface-owner-policy-source.json) include both helper bodies, declarations and the provider
cost. Repeated-use benefits and whole-agent cost remain unmeasured. Do not hide
helpers in a prelude or add them only to one treatment. The next authoring
experiment must remove repeated obligations through a checked reusable contract
or simpler source form, then count cold setup and declared reuse independently.


### Retained-input source accounting

The direct retained-transaction client removes an ordinary forwarding wrapper,
but its complete authored source costs **912/917 tokens**, versus **896/898**
for the preceding client (cl100k/o200k). That is about 1.8%/2.1% more. Including
the common provider once per treatment gives 1,428/1,435 versus 1,412/1,416.
See [the reproducible accounting](authoring/resources/transitions.py) and
[record](../docs/spec/results/surface-retained-source.json).

Both sides are Surface clients. Their twenty common literal observations agree;
four added refusal cases are new behavior coverage, not a full-contract
comparison to the older client. The counts include declarations, comments and
remaining terminal-policy bodies. This is neither the Surface/Core acceptance
ratio nor a whole-agent cost measurement. Repeated declarations and ordinary
cleanup policy remain compression targets; relocating a body alone does not
establish a reduction. Keep the explicit clients as controls for scoped syntax.

## Private retained-owner helper cost

The complete owner-helper source uses **415 tokens** on both pinned tokenizers,
versus 368 for the previous pure policy helpers and 329 for the direct client.
That is **26.1% more** than the direct form for this single task. Including the
common provider gives 677 versus 630 and 591. Nested composition preserves the
thirteen-case behavior but does not itself compress cold source. Every helper
body, contract and provider remains counted; reuse and whole-agent cost remain
unmeasured. The minimum 2x gate is still open.

Run `.venv/bin/python surface/authoring/resources/helpers.py --output /tmp/vive-helper-counts.json`.
The script validates retained independent observations before counting complete
source. It compares Surface forms only; it does not establish a Surface/Core
acceptance ratio or general equivalence.

[Count record](../docs/spec/results/surface-owner-helper-source.json).


## Exact private outcome inputs

The explicit parameter program costs 488/490 tokens (cl100k/o200k); inferring its
closed private input contracts reduces that to 469/470, about 4%. All declarations
and helper bodies remain counted. Both forms emit identical Core text for five
entries and two strategies, and the separate reference/native oracle passes.
This is one development Surface-to-Surface measurement, not a direct-Core ratio
or an agent study. The [cost report](../docs/spec/results/surface-outcome-inference-cost.json)
also retains warm checker CPU overhead instead of treating inference as free.
Minimum source/whole-agent 2x acceptance remains open.

## Private operation body screen

The qualified experimental body uses 48 tokens versus 94 for a shorter admitted
Core control on both pinned tokenizers: about 1.96× smaller for this fragment.
Charging the provider leaves roughly 3.2% fewer tokens; receiver helpers reduce
that further. Neither the isolated fragment nor whole-agent acceptance meets the
minimum gate. This explicit-body spelling remains experimental. Keep improving
the source and required context without hiding provider, helper or repair costs.
See [the complete accounting](authoring/operations/README.md#explicit-body-experiment).

The separately qualified direct-continuation variant reduces that fragment to
43/94 tokens (about 2.19×) on both encodings with identical generated Core and
matched finite observations. Provider-inclusive savings remain about 3.6%.
The aggregate and whole-agent gates are still open, and work continues beyond
this local ratio. D54 subsequently qualifies the direct-continuation spelling
through the [public loader](tests/operations/composition/ADMISSION.md); the token
record retains its original experimental pin and is not a new agent study.

## Nested lifecycle source diagnostic

The [execution-qualified nested experiment](authoring/operations/SETTLEMENT.md)
uses 42/103 tokens for inferred settlement, 53/103 for explicit bindings,
57/134 for actual generation observation and 56/124 for the ambient-duty case
(Surface/Core, identical on both encodings). Local factors range from 1.94x to
2.45x. The explicit alternative misses the floor; none establishes the aggregate
or whole-task gate. Provider/helper-inclusive savings are about 3.5–5%, and
selected-table-plus-client ratios are roughly 0.91–0.93 before request/teaching
and repair costs. Preserve this context bottleneck when pursuing larger gains;
do not claim a whole-agent win from the shorter source fragments.

The [operation-context comparison](authoring/operations/CONTEXT.md) adds the same
complete selected contract to both clients. Source plus JSON retrieval totals
590/641 tokens (cl100k) and 600/651 (o200k), Surface/Core: about 8% fewer. For
this 43/94-token pair, any common context above eight tokens removes the isolated
2× ratio. This arithmetic is a limitation of this development fragment, not a
forecast for larger tasks. Continue useful-client and repair-cost work rather
than hiding shared context or weakening resource obligations to improve the ratio.


## Qualified private projection diagnostic

The [complete two-getter control](tests/projection-catalog/accounting/README.md)
qualifies group Source, exact prototypes and compact informed Core before
counting. A fresh joint replay preserves 23 frozen histories through
115 Reference/230 native observations. All three runtime/tool/control archives,
executed validators and the source scope are bound to exact Git objects before
the pinned tokenizer loads. Independent raw and direct tiktoken audits agree.

Group Source uses 157/159 root tokens, explicit Source 166/170 and Core 251/252
(cl100k/o200k). Complete root/provider/host totals are 1,093/1,096,
1,102/1,107 and 1,187/1,189 respectively. Both local and complete 2× flags are
false. Common provider/host cost is 936/937, so even an empty Source client
cannot reach 2× under that unchanged setup. The group saves only 9/11 tokens
over exact prototypes; useful syntax and identical G/E emitted products do not
establish an aggregate efficiency win.

This is a different job from the full-ordering A3 negative result. Neither
replaces the representative corpus or failure-inclusive whole-agent gate.
Language-source totals omit compiler products, host binding/observer code,
teaching, retrieval, requests and repairs; actual distinct reuse remains
unmeasured. Prioritize abstractions that remove useful application plumbing
and unnecessary required context, with equally factored Core controls and
independent semantics frozen before implementation.

## Complete focused-maintenance source screen

The [six informed edit fixtures](tests/context/focused-edits/SOURCE-COUNTS.md)
retain all twelve before/after pairs. Both encodings and explicit program/provider
frames yield 48 ratios; none meets the 0.50 threshold. Program-only ranges 0.722–0.818 and
provider-inclusive 0.821–0.885, with every C−2S negative. Unchanged repetition
cannot reach the source floor. The planned E05 context/repair diagnostic must
remain separately labeled; smaller context does not fix this source result.
No actual provider usage, native replay or matched-static-guarantee acceptance
is measured by this recount.
