# Register before generating

**Draft protocol; no acceptance cohort is registered here.** This extends
[the published token target](../../TOKENS.md), preserving the previous pilots
as development studies. Exact tasks and settings must be frozen before the
first accepted measurement request; an accountant pass cannot supply that freeze.

## Capability and oracle readiness

Use 24 independent tasks, initially allocating four slots to each family below.
The table identifies coverage obligations, not final tasks or hidden answers.
An independent task author must select concrete inputs, expected observations,
misuse refusals and repairs without looking for favorable language ratios.

| Family | Coverage the task author must preserve | Current boundary to review |
| --- | --- | --- |
| Scalar/domains | Checked arithmetic, control flow, nominal distinctions and helper composition | Normal scalar/copyable-outcome profile; fixed transport limits |
| Records/collections | Useful client composition, allocation refusal, relocation and final custody | Bounded explicit collection instances; no assumption of general Surface generics |
| Resource protocols | Success/error cleanup, partial effects, wrong-instance duties and fallible finalization | Synchronous scoped profiles; include SSH alongside other relevant resource examples |
| Concurrent work | Disjoint/overlapping access, child results, cancellation versus quiescence | General Surface concurrency remains an integration prerequisite |
| Foreign/query integration | Exact grants, byte windows, malformed results, alias/publication and context discovery | Qualified word/read-only byte connectors; richer host contracts remain separate |
| Maintenance | Imported dependency edits, invalid contracts, stale revisions and behavioral repairs | Actual context/edit tools and independent full-flow acceptance |

For each selected task, qualify independently authored Surface and idiomatic
direct-Core controls through actual admission, Reference and appropriate native
profiles. Also qualify wrong-result/guard/order/custody mutations. Give both
treatments equivalent libraries, setup and target capabilities. Review direct
Core for avoidable verbosity; generated Surface lowering is not that control.

Do not run the broad acceptance cohort until every registered task has a usable
grader and required capability. If a capability is unavailable before any model
request, record readiness as blocked and continue implementation or a separately
named development study. If a defect emerges during the cohort, retain all
failures and consumed usage; stop and register a separately labeled cohort after
repair. Never remove the losing task or silently modify its oracle/primer.

## Freeze the experiment

Retain a reviewed Git revision and explicit paths for tasks, hidden tests,
handwritten controls, library contracts, primers, tools and the grader. Specify
which facts each agent may retrieve; grader answers and handwritten solutions
must not be included in its task context. Publish them after the study when
appropriate for reproducibility. Keep credentials and private board history out
of prompts and retained artifacts.

Register model/provider IDs, observable version/settings, effort, CLI/API
versions, tokenizer versions, repetitions and deterministic run ordering.
Alternate treatment order within paired tasks and disclose residual drift;
a named provider model is not an attestation of immutable weights. Preregister
success floors, all attempt/token/time budgets and stop rules. Retain every
attempt and the exact model-visible material, including repeated repair context.

Choose a cold-start policy and explicit finite reuse counts. Charge task-specific
declarations, adapters, context retrieval and tool output wherever incurred.
Separate shared library implementation costs and API exposure consistently.
Adapters may expose a contract, not precompute one treatment's task. Do not hide
source/setup in an unlimited prelude or multiply independent small savings.

### Metering readiness

Two tool-free connectivity probes on 2026-11-23 returned the expected
literal response and exited 0. Claude Code 2.1.331 reported
`claude-opus-5-5` and the four provider usage fields audited by the
[development pilot](../resource-pilot/provider.py). The `codex-glm` launcher
reported Codex CLI 0.171.0, with `input_tokens`, `cached_input_tokens`,
`cache_write_input_tokens`, `output_tokens` and `reasoning_output_tokens` in
its completed turn. The GLM CLI receipt did not identify the resolved model.

The [Claude receipt adapter](README.md#normalize-a-claude-code-receipt)
matched every category in four retained E05 results at study revision
`1d63a712d748744b04cb3ba3732c5b0ba9bd0a35`, using the verified
`e05-supplied-study` release payload. Each original process and adapter
invocation exited 0. The categories sum to 3,010 for Surface/full, 3,118 for
Core/full, 3,157 for Core/focused and 3,575 for Surface/focused. The [study
summary](../resources/maintenance/results/study-01.json) records the original
counts and asset digest.

Three new tool-free Claude Code 2.1.331 probes on 2026-11-24 ended with
credit-balance errors (process exit 1). The adapter exited 2 on each saved
receipt and all four categories remained unknown. The active Claude
configuration still needs a successful live preflight before registration.

Before selecting the GLM configuration, capture the resolved model identity
and verify the gateway's raw counter mapping against the CLI receipt for
cold, cached and interrupted requests. Include generation and repair probes
with nontrivial output outside the held-out roster. Confirm which counters are subsets
and which are disjoint before computing an aggregate. Pin the model settings
and exact model-visible context on both treatments. The initial probes
establish connectivity and field presence.

An additional development check used three fresh CLI sessions with no tools.
The first two prompts requested a JSON array of the integers 1 through 128.
The third gave a rejection reason for the earlier length and requested 1
through 129. The three arrays matched exactly. These prompts are outside the
held-out roster.

| Probe | Exit | Input | Cached input | Cache write | Output | Reasoning output |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Generate | 0 | 90,132 | 87,898 | 0 | 267 | 8 |
| Repeat the same prompt | 0 | 90,132 | 90,132 | 0 | 286 | 27 |
| Repair the requested length | 0 | 90,149 | 87,898 | 0 | 271 | 10 |

The repeat reported fully cached input, and the first request already reported
cache reuse. In a separate interruption probe the CLI emitted `turn.started`,
received SIGINT, and exited 1 without `turn.completed` or an observed usage
value. Record that usage as unknown. The completed receipts still lack a
resolved model identity, and the gateway's counters remain to be reconciled
before assigning disjoint token buckets or registering this configuration.

#### Direct gateway development probe, 2026-11-24

The configured Chat Completions route reported `vllm/GLM-5.3-NVFP4` on
all four complete tool-free requests. A literal smoke passed. A generation
prompt with a fixed 760-record prefix requested a bare JSON array of 1 through
128, then repeated the same prompt. The repair requested 1 through 129. The
first generation matched exactly. The repeat and repair responses included
extra content and failed the exact JSON-only check.

| Request | Process exit | Inspector exit | Exact result | Prompt | Completion | Total | Cache read | Cache create | Reasoning |
| --- | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Literal | 0 | 0 | Pass | 21 | 57 | 78 | 0 | 0 | 50 |
| Generate | 0 | 0 | Pass | 7,094 | 282 | 7,376 | 0 | 6,912 | 23 |
| Repeat | 0 | 0 | Fail | 7,094 | 797 | 7,891 | 6,656 | 256 | 138 |
| Repair | 0 | 0 | Fail | 7,108 | 827 | 7,935 | 6,656 | 256 | 231 |
| Interrupt | 130 | 2 | Unobserved | Unknown | Unknown | Unknown | Unknown | Unknown | Unknown |

The interrupt observer saw a streamed chunk without usage and sent SIGINT
before consuming a final meter. The inspector received a zero-byte receipt.
The request could still have consumed provider tokens. The [offline receipt
inspector](README.md#inspect-a-glm-gateway-receipt) checked the four completed
bodies and three separate read-only review replies. These probes establish
which counters the gateway reports and demonstrate observed cache reuse.
Backend version attestation, CLI reconciliation and a disjoint bucket mapping
remain open for cohort registration.

An offline reread of the four saved completed bodies found one shared
reported `system_fingerprint` digest:
`786879f08487370a393d99f4be43ca62317c355993f929f593902dbf4c3da36a`.
The interrupted receipt had no fingerprint or usage. This provides a
comparison key for future matched probes, not an attestation of which
backend handled the requests. No tokens were reassigned.

The four saved Chat Completions bodies each contain a completion `id`; none
contains a separate body `request_id`. The interrupted probe retained neither
an identifier nor a final meter. These probes were separate from the CLI
probes, so neither the completion IDs nor the shared fingerprint join the
two sets. Before normalizing counters, capture both views of the *same*
requests and record a gateway-confirmed correlation key and the exact CLI
and gateway versions. Keep the raw keys and headers private, publish only
the reconciliation result, and keep incomplete pairs out of approved
normalization evidence without dropping their known usage.

## Grade before counting a success

Record first parse, semantic/admission and independent behavior successes
separately. A zero compiler exit is not a completed task. Require the same
values, ordinary outcomes, modeled traps/Faults, publication, resource effects
and permitted schedule observations in both treatments. Retain relevant native
sanitizers and real adapter evidence separately from a scripted model.

Grader infrastructure failures, invalid host calls, provider errors, compiler
defects and language refusals need distinct records. An infrastructure limit is
not a type verdict. Failed attempts and timeouts stay in cost totals. An
unobservable final meter leaves accounting incomplete; it never becomes zero.
Preserve source/tool pins and actual command receipts for replay.

## Report without hiding the difficult cases

Run [the accountant](accounting.py) only after independently auditing the supplied
records. Publish every task, family, model and repetition, successful-pair ratios,
failure-inclusive totals, success sets, first successes, repairs and undefined
values. Do not pool model configurations to conceal a regression.

Preregister paired uncertainty analysis and its sampling unit. Repeated attempts
on one task are not independent tasks; model configurations and task families
are separate strata. Small finite samples do not establish worldwide or
population superiority. Match compilation, runtime, safety and deployed-feature
guards separately. A source-token win establishes neither faster native code
nor a smaller complete deployment.

S3/G2 remains open until the actual registered study meets both minimum 0.50
ratios and its independent success/behavior criteria. Reaching that floor starts
the next improvement cycle. Rust/C++/Python/Mojo comparisons and S7 application
parity need their own strong controls; Core-only results do not establish them.
