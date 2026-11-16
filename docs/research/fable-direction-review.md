# Fable direction review: shared mechanisms before more syntax

The [post-Lean follow-up](lean-surface-contract-derivation.md) records current
implementation paths and the next bounded derivation experiment. The first
consultation documented below completed successfully. A separately requested
second maximum-effort Fable run exhausted its usage allowance before returning
a report; no second-review conclusions are attributed to it.

Owner-requested independent review, completed 16 November 2026. The read-only
consultation used **Claude Fable 5.2**, requested maximum effort; its result
reports only `claude-fable-5-2` in model usage, `is_error: false`, and process
exit 0. It inspected the existing repository with Read/Glob/Grep, without MCP,
builds or writes. The brief identified source base `7b5ad55b2`; subsequent work
retained evidence and documentation. This was a source review, not a frozen
qualification or fresh benchmark. The recommendations below include Root's
corrections; they are not a verbatim model transcript. The [retained consultation summary](results/fable-direction-review-20261116.json)
links the sanitized private Release payload, exact restore inventory and successful
upload/download/offline inspection receipts.

The next useful change is **one checked call plan for more call shapes**, tested
first on a consumed owner returning three distinct owning alternatives. That
addresses the [observed binder gap](owning-variant-call-inputs.md) directly.
It also creates a place to remove repeated lifecycle machinery without choosing
new object semantics or promising an optimization will rescue an unsafe ABI.

## Disposition

| Recommendation | Decision and smallest useful experiment |
| --- | --- |
| Signature-directed call binding | Prioritize. Reuse existing checked signature/operation machinery; admit one consumed owner with a three-arm owning result. Preserve all current call shapes and independent refusals. |
| Typed lowering and obligation state | Incremental extraction after the first shared plan. Represent exact places, custody exits and cleanup obligations before printing. Reuse cleanup tails only where state and observable order agree. |
| Derive repeated binding contracts | Prototype generation/derivation from the fresh visible provider schema. Keep explicit refinements, lifecycle policy and effect bounds. Count provider, query, teaching and repair costs. No new `use core` grammar is adopted. |
| Ordinary inferred settlement | Candidate only. Require explicit phase-specific normal-exit policy, including permitted data loss and error combination; retain explicit matching and existing operation contracts. |
| Agent familiarity and repair | Compare reversible familiar spelling, compact source-like context, uniform constructors and fix-carrying diagnostics on failure-inclusive tasks. No spelling or format change is selected. |
| Per-function lowering | Evaluate migration using the existing package path; preserve current inline behavior and dual-mode tests until the relevant families pass. No immediate default switch. |
| Small direct result carriers | Narrow to one unrestricted word plus status, or a proven bounded tag/payload contract. Compare current workers and HostABI.byValue first; do not pack two arbitrary words plus failure into two words. |
| Representation-based sharing | Later measured candidate, not a default. Include semantic identity, address promises, provider behavior and complete descriptor/dispatch costs. |
| Facts-only native emission | Compare selected existing idiom renderers against facts-only controls on the same hosts. Keep a renderer when the control loses useful performance. |
| Compiler/query latency | Inspect current declaration-query integration and reproduce a real stage bottleneck before adding tools. Keep C as the baseline and retain bounded scaling tests. |

## Call plans need more than occupancy

The existing operation model is a useful starting point, not universal call
authority. A shared plan must retain exact nominal types, per-exit occupancy,
origins and anchors, loans, snapshots, host grants, mobility, visibility, effects,
refinement failures and finalization rules. An unchanged occupied Core word may
have been written back; it is not automatically a read-only value. A retained
owner may have changed contents. Surface's distinct scalar snapshots remain
intentional. Required semantic facts and optional optimization summaries remain
separate, as in the [value-use review](value-use-and-call-transport.md).

First freeze accepted/refused Source cases and independent data/events for
`Dirty -> Done(Clean) | Pending(Dirty, Code) | Unknown(Uncertain, Code)`.
That notation describes the contract, not newly admitted syntax. Check selected
arm, exact owner identity, error zero, pending suffix and terminal duty through
actual Core admission, Reference and native execution. Preserve existing writer
packets and their same-score semantic faults. A synchronous withheld receipt
must not be presented as async quiescence or permission to release live storage.

Factor only mechanics that are actually shared. For unchanged lowerings,
byte-identical Core is a useful initial regression control. Intentional cleanup
sharing or different worker structure may change text while preserving behavior;
those changes need independent semantic/admission controls, not a permanent
text-identity rule. Avoid rewriting the entire compiler before delivering this
one missing call shape. Coordinate with the Core team's batched structured-body
lowering work before touching its parser/checker/emitter paths.

## Cleanup must preserve policy, not merely discharge a slot

A trap finalizer such as `Dirty using discard_dirty` does **not** authorize
silently discarding buffered bytes on an ordinary successful return. An inferred
settlement experiment must state the normal-exit policy for each resource phase,
what happens when settlement fails, which causes survive, and whether a pending
duty can escape. Retain error zero, primary and cleanup causes, observable
ordering and consumed-versus-retained errors.

The review's abbreviated `queue(clean, a, b)?` is not an implemented replacement
for the writer's explicit report construction. A retained owner plus error and a
parent returning a different named report require an explicit conversion and
settlement policy. Existing operation-language evidence remains valid; do not
remove that language while extracting common mechanisms. Defer additional
special-purpose syntax when a shared mechanism can solve the case.

## Agent cost is a whole task

Report scalar, resource, composition and maintenance families separately. Include
complete source, visible context, provider-reported totals, setup amortization,
repairs, retries and independent acceptance. Existing scalar counts and one
repair failure do not establish a universal limit on syntax improvements.
Familiarity can affect reasoning and repairs even when punctuation savings are
small. Use repeated tasks and more than one available model before a default
change. The minimum whole-agent 2x gate remains open, with improvement beyond it
still the objective.

Compare source-like visible summaries with existing structured presentations;
do not ban JSON machine protocols or remove revision/freshness authority. Keep
all setup and generated binding costs visible. A derived declaration that saves
nine authored lines may still lose if each task needs expensive retrieval.

## Physical conventions and size

Current native workers already support selected by-value inputs. Inspect
`Core/Native/WorkerPrototype.lean`, `CallOperands.lean` and `HostABI.lean` before
calling the existing design universally pointer-based. Core ordinary input
write-back, output staging, aliases and failure sentinels remain requirements.

Two arbitrary 64-bit results have 2^128 possible values; adding a distinct failure
requires additional representational capacity. The small carrier pilot therefore
starts with one word plus explicit status, or an explicitly proved restriction
on the available result states. No sentinel may collide with ordinary Err0 or
valid payloads. Preserve canonical entries/adapters and the current wider path.
C aggregate return rules differ by target: consult the selected
[Windows x64 convention](https://learn.microsoft.com/en-us/cpp/build/x64-calling-convention)
and [AAPCS64 result-return rules](https://github.com/ARM-software/abi-aa/blob/main/aapcs64/aapcs64.rst#result-return).
Target code inspection and execution, with and without LTO, determine usefulness;
a small C struct does not itself guarantee two registers everywhere.

Sharing candidates must include destructor/equality/provider behavior, nominal
and callback identity, active loans and mobility, descriptors, adapters,
relocations and lost specialization. The earlier layout-sharing kernel is a
lead, not full-language deployment evidence. Pure programs must acquire no
mandatory scheduler or sharing runtime. Keep retained-root attribution and
facts-only renderer controls in the [Core plan](../../core/PLAN.md).

Reproduce historical compiler regressions at current pins before treating them
as current defects. Measure checking, expansion, rendering, native compilation,
linking, edit invalidation and memory separately. Defer speculative tuning while
retaining correctness, budget and pathological-input tests. A new native backend
requires a demonstrated bottleneck; the present C pipeline remains the control.

## Execution and adoption

The [Surface plan](../../surface/PLAN.md) owns the call-plan slice and authoring
experiments. The [Core transport plan](../../core/design/value-transport-plan.md)
owns physical candidates, in coordination with Jeff. These changes select work,
not source syntax, a cleanup default, a binary ABI or a theorem. Any actual
admission/interface change still reviews both specs and compatibility contracts.


## First implementation follow-through

The consumed-owner variant binder is implemented at `51d6c17b8` using shared
closed call roles, explicit custody transfer and selected-owner cleanup. Its
[separate qualification](../../surface/tests/resources/buffered-writer/uncertainty/QUALIFIED.json)
at `89bd36e6e` follows peer structured-file integration and freshly built required
Core tools. It preserves six original histories and three separate cleanup
controls, with actual native file/event checks and same-public-report replay
faults. This is bounded functional evidence for the first recommendation, not a
binary-size, compile-time or whole-agent cost win. Existing operation syntax,
explicit settlement and C/public ABI remain in place. The peer file-frame path
reuses ModuleContract/PackageEmitter; future extraction must build on that path.


The [combined retained evidence](results/consuming-variant-linux.json) preserves
the native gate and separate failed/corrected full regressions. The corrected
full at `662c4667a` passes2,877tests; later peer intake has targeted checks and
identical standalone Core products, not another full pass. Private Release,
download, inventory, restore and offline inspection all succeed. Review advice
and finite implementation evidence remain distinct from optimization gains.


## Authoring control: a useful improvement, still below the target

The [maintained study](../../surface/authoring/consuming-variants/README.md)
compares a hand-authored Core client with the same resource policy and a fused
Source client. Removing an optional private Report/encoder reduces authored
Source text, but replaces named internal payload structure with numeric score
positions. Maintained Source865/866 versus corrected Core1055/1061 tokens is
below the required2x source gate; shared provider847/850 and whole-task costs
remain separate. Inline Source exceeds the slot budget; only shared mode passes.
The ten matched contexts do not cover every policy arm.

The earlier six-history Core control passed while still misencoding an unused
close-error field. A separate literal counterexample reproduces that defect;
corrected control and Source match it. Preserve that negative result and the
original Source count loss. This strengthens the priority of derived contracts,
per-function planning and independent failure controls; it does not select a new
grammar, cleanup default, representation or unique optimum.
