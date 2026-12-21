# Surface development plan

Surface programs can use typed procedures, libraries and mixed Surface and Core packages. Start with the [quick start](README.md) to build one. Use the [Surface specification](spec/SPEC.md) to decide whether an operation is supported and the [CPU guide](../docs/spec/CPU.md) to choose a target.

Two product goals guide development. Agents should be able to complete the same tasks with fewer tokens. A DefraDB implementation in Vive should match the existing database’s behavior with a smaller deployment and competitive performance.

<a id="current-checkpoint-and-immediate-priority"></a>

## Release priority

Follow the [joint release sequence](../docs/surface-core-plan.md#release-sequence-and-developer-requests).
First replay draft 491 migrations on copies, comparing observed writes,
widths and exits as well as results. Then use the
[package edit trial](../docs/surface-core-plan.md#first-joint-deliverable)
to improve repair cost and incremental feedback. Keep interfaces and stored
closures on their checked paths. Try serialization as generated ordinary
source before proposing syntax. Freeze the independent S3 cohort separately.

### Before the Surface syntax lock

Keep one grammar. Use the [authoring paths](SYNTAX.md#choose-how-much-syntax-to-read)
to limit context without restricting valid programs. Apply this checklist to
the same compiler and SDK that will be offered to users:

| Decision | Release check |
| --- | --- |
| Keep module placement and forwarding exceptions explicit | Compare the grammar and prose with accepted and rejected source. Include a positional tail after forwarding overrides. |
| Prefer commas between existing and fresh refusal outputs | Run the [mixed exit and width controls](authoring/README.md#compare-pre-lock-spellings). Keep valid compact groups and require the same slots, values and arithmetic widths. |
| Keep `match try`, `.=` and explicit ownership | Run the [recovery controls](authoring/README.md#check-recovery-before-proposing-a-new-binding). Do not add shorthand, mode delimiters or another recovery spelling on token counts alone. Use distinct byte and cell domains at unit-sensitive boundaries. |
| Make forwarding and numeric edits reviewable | Compare [checked calls, steps and effects](EDITING.md#compare-two-package-trees). Verify selected places, origins, exits, conversions and observed writes independently. |
| Preserve meaning when formatting | Check [spacing previews](EDITING.md#preview-checked-spacing) twice, including imports and a changed dependency. Preserve adjacency outside the checked subset. |
| Keep generated declarations tied to their suppliers | Run the [current-source controls](authoring/README.md#check-current-source-before-a-lock). Test direct and generated callers, omitted and explicit defaults, both guard orders and quoted type operands. Reject stale approvals before any write; keep unreachable edits quiet. |
| Check lexical identity independently of lowering | Follow the [source evidence plan](../docs/surface-core-plan.md#independent-source-and-exit-evidence). Change a nested parameter name, an inert declaration and an explicit versus forwarded input separately. Require the intended read point, selected place, result and exit even when every backend agrees. |

A passing development trial is not a lock. Require a common candidate,
unchanged SDK clients, proof replay and performance evidence on both
release hosts. Agree on a provisional freeze and register the independent
S3 comparison before collecting held-out attempts. Require S3 and joint
compatibility approval before making the permanent commitment.

## Open decisions

For the package trial, let an agent request the smallest unresolved condition
and its source facts. Show where a generated name came from and which
signature or policy won. Compare diagnostic order after permuting independent
declarations before tuning how inference wakes dependent goals. Check that
formatting and suggested edits preserve grouping and bindings. Measure complete
repair attempts, including extra queries. Keep proof detail optional and out
of ordinary source.

The [joint plan](../docs/surface-core-plan.md) tracks work that needs both teams. For the next action on a specific experiment, start with the [recovery checkpoint](STATE.md).

### How should a Surface caller request a checked mutable traversal?

A [serial loop](tests/libraries/scoped-byte-traversal/README.md) stops on the first callback error. The [opt-in Surface trial](tests/libraries/scoped-traversal-bridge/README.md#current-source-opt-in-port) exercised a narrower total visitor on its pinned compiler, not the current release. Keep [#75](https://github.com/vive-code-lang/vive/issues/75) experimental: [descending keys](../benchmarks/results/2026-12-12-descending-keys/README.md) did not justify a worker per field. Require a different measured caller before promoting syntax.

For a new caller, observe the logical index at visitor entry, not just the final bytes. A constant store can hide every wrong index. Also observe the writes visible on each exit and when the parent regains access. Exercise launch refusal, overlapping access, read-only mutation and a loan that escapes its scope.

### Does Surface halve the cost of authoring programs?

The [authoring studies](authoring/README.md) supply development tasks, and the [accounting tool](authoring/acceptance/README.md) can score recorded attempts. The [held-out comparison](https://github.com/vive-code-lang/vive/issues/76) needs independently specified generation and repair tasks. [Register the comparison](authoring/acceptance/REGISTRATION.md) with equivalent library access, graders and metering. Measure both complete source and complete agent tasks against idiomatic direct Core. S3 below describes the target.

### Which DefraDB behavior should the first application comparison cover?

The [indexed reopen replay](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/tests/upstream/INDEXED-REOPEN.md) exercises two upstream engines. The [Vive service](../examples/durable-kv/README.md) exercises persistence and recovery. [Agree on the comparison](https://github.com/vive-code-lang/vive/issues/25) by naming the baseline revisions, shared corpus, expected outputs and artifact owners. Run the selected history against each implementation and compare persisted state as well as client responses.

A concrete client helps decide whether to add a library operation. For example, the [typed map](../core/tests/integration/typed_modules/map_iteration.vive) can yield a borrowed key and value during a catalog walk. A [private word hashmap experiment](tests/stdlib/hashmap-pair/QUALIFIED.md) returns a copied pair while advancing a drain or consuming iterator. Use the [pair design](design/pair-yield-transport.md) when the selected application needs that ownership transition.

## Milestones and gates

Each milestone names a claim and the evidence it requires. A package that already builds and runs can serve as a control for S3 while the task comparison is still open.

| Milestone | Evidence to collect | Original gates and backlog |
| --- | --- | --- |
| S0 · Shared context | An agreed [decision record](DECISIONS.md), [Core boundary](CORE_INTERFACE.md) and [research map](RESEARCH.md). | Context checkpoint |
| S1 · Language behavior | Independent expected values, refusals and cleanup for the declared subset, including the [feature](FEATURES.md) and [resource](RESOURCES.md) cases. | G0 · B002, B004, B005, B016 |
| S2 · Complete execution | Follow an authored program through lowering, Core admission, reference execution and a real native caller. Include failure paths and rejected programs. | G1 · B004, B007, B016 |
| S3 · Agent authoring | Calculate per-task Surface/Core token ratios. The median must be at most 0.50 for both source and whole tasks. The same target applies to cost per accepted task, counting every attempt. See the [accounting rules](TOKENS.md). | G2 · B003, B010, B017 |
| S4 · Compiler cost | Compare cold checks and rebuilds after private and public edits. Check diagnostics, invalidation and execution, then measure CPU time and peak memory. | G3 · B006, B009, B010 |
| S5 · Safe composition | Exercise partial initialization, owner transfer, cancellation and cleanup in programs that compose records, outcomes and resources. | G4–G5 · B002, B004, B007 |
| S6 · Representation and size | Compare equivalent programs and identify which code reaches the final artifact. Measure useful work and compilation cost for each representation. | G3–G5 · B009, B013–B016 |
| S7 · Application migration | Compare independently specified migration and recovery behavior, deployment size and performance on matched DefraDB builds. | G6 · B008, B011–B014 |

<a id="realistic-path-from-the-master-findings"></a>

The [original requirements](../docs/vive/05-requirements.md), [backlog](../docs/vive/13-roadmap.md) and [first-principles review](../docs/vive/17-first-principles.md) explain the gate IDs and the alternatives under study. The 2× target uses direct Core as its baseline. Comparisons against established languages need their own controls.

## Compiler scaling follow-ups

The [frontend study](../benchmarks/results/2026-11-16-surface-frontend-cutover/README.md) compares standalone, package and framed programs. The [scaling study](../benchmarks/results/2026-11-14-linear-compiler/README.md) separates checking, rebuilding and export. For a new optimization, time the stage that does the extra work and check the complete command on the same workload. In particular, retargeting an import can change the dependencies of a failed lookup even when the name stays missing. The [lookup experiment](../docs/research/math-corpus-coverage/experiments.md#refresh-a-missing-surface-lookup-after-retargeting) supplies a two-edit correctness case for reuse.

The [typed diagnostic replay](tests/editing/diagnostic-islands/README.md) checks fresh source overlays. The former scalar observer’s [compiled CLI timings](../benchmarks/results/2026-12-11-surface-compiled-edit/README.md) on a failed private helper and repair missed the 10% threshold for adopting snapshots. Measure a persistent compiler separately before changing how an editor checks successive revisions.

## Value-use contracts and call transport

Start with the [Surface–Core interface](CORE_INTERFACE.md) when changing how values cross a call. Check when an argument is copied, which place a loan refers to, and who owns each value on return or refusal. The [transport review](../docs/research/value-use-and-call-transport.md) and [Core plan](../core/design/value-transport-plan.md) explain how these rules constrain optimization. Use the [design notes](design/README.md) for the rationale behind individual mechanisms and the [testing guide](TESTING.md) to choose an independent observation.

## Completed milestones and evidence

The [previous plan at `6110b259`](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/PLAN.md) records the sequence from scalar inference to collection facades, including original failures, tool revisions and test counts. The [earlier plan at `55943b26`](https://github.com/vive-code-lang/vive/blob/55943b26ed1de6a2b16035995934688ecf4091a6/surface/PLAN.md) preserves the first milestone narratives. For a specific run, follow its fixture or report from the [research map](RESEARCH.md) or [checkpoint history](history/README.md).

When a decision lands, update the owning guide and link the qualification beside its fixture. Replace the resolved question here with the next decision it enables. Follow the [documentation standards](../docs/documentation.md) and the [paired specification workflow](../docs/spec/README.md) for a change to observable behavior.
