# Repair the same contract

This follow-up uses the same six public scalar tasks, independent oracles,
corrected primers, model configuration, alternating language order and native
profiles as the [generation pilot](../PROTOCOL.md). It is a development cohort,
not held-out acceptance. Each task now starts with an intentionally broken
program and the real grader's first diagnostic or oracle mismatch. The provided
seed is part of task context, not a failed model submission.

Freeze all twelve seeds and this protocol before qualification or model calls.
The defects are matched by behavior, rather than by identical character edits:

| Task | Seed defect in both languages |
| --- | --- |
| Triangle | Accumulate before incrementing, summing 0 through n-1 |
| Difference | Widen the declared/guarded input boundary from 10 to 11 |
| Clamp | Omit the final function/procedure terminator |
| Implication | Compute disjunction instead of implication |
| Tariff | Charge two instead of three after the first five units |
| Compose | Increment by two in the shared helper; Core guards its altered bound |

Before any request, qualify every seed: the clamp must refuse during Surface
checking/lowering or Core loading/checking/export; the other five must pass
admission and reach an independent Reference mismatch. The full original input
set and four native profiles remain necessary for accepting a repair. A seed
that already passes, fails for an unrelated reason, or hits an infrastructure
error invalidates the setup before model work begins.

The prompt supplies the original contract, language primer, broken source and
actual feedback; it does not reveal the defect table above or any fixed source.
Cap feedback at 3,000 characters as before. Normalize local workspace prefixes
to `$WORK`/`$VIVE_ROOT` before sending feedback; count and retain the exact text
sent. This prevents local directory names from becoming language context.
Keep the complete unnormalized compiler logs privately.

Allow at most three model submissions for each of the twelve seeded tasks,
900 seconds and the USD 2 client API-budget setting per request, with actual
provider usage retained even on failure. No human edits to model source are
allowed. Each retry receives all previous submissions and feedback. All seed
context, teaching, generated source, diagnostic/repair exchanges and failed
attempts count in the consumed totals. Keep first-repair and eventual success
separate. An unknown usage field cannot become a zero cost.

Report every task and both languages, all-attempt totals, tokens per accepted
task and paired successful ratios. Keep this repair cohort separate from new
generation: different prompt material and a later compiler build do not support
an isolated causal claim. No source/agent 2x gate, application-speed claim or
universal one-shot guarantee follows from these twelve public repairs alone.
