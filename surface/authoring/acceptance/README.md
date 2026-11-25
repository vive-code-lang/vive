# Measure the whole task

This is preparation for [issue #76](https://github.com/vive-code-lang/vive/issues/76),
not a registered or completed acceptance study. The existing six-task generation
and repair pilots remain development evidence at their original revisions.
Their results do not meet both minimum gates. See [the target](../../TOKENS.md).

The new [accountant](accounting.py) checks arithmetic on supplied task records.
It retains failed requests, cache input, repairs, interrupted tasks and unknown
usage; it reports each model configuration separately. It does **not** verify a
program, meter a provider, establish a fair baseline or attest a registration.
Its output always states `language_acceptance_established: false`.
The treatments are specifically Surface and direct Core. A future three-policy
object-model study needs distinct treatment/condition identities; it must not
pretend different policies or cold/reuse conditions are different models.

## Before a real cohort

Follow [the registration and readiness protocol](REGISTRATION.md). Freeze at
least 24 independent tasks across six families, at least two named model
configurations, versioned tokenizers, repetitions, order, budgets, success
criteria and equivalent library access. Include generation and repair.
An exact task roster, independent graders and complete controls are still
required; this directory supplies no hidden acceptance corpus.

Before collecting any model attempts, the roster owner can check the declared
registration and count the planned records. Use the same JSON wrapper as the
accountant with just the `registration` field.

```sh
.venv/bin/python surface/authoring/acceptance/accounting.py registration.json \
  --registration-only --output /tmp/vive-registration-check.json
```

Exit 0 means the declared structure passed. The output lists the task counts
by family and the number of records to collect across models, repetitions and
treatments. Verify the actual Git pins, private task and grader revisions,
model settings, and qualified controls through the registration protocol.

Qualify every selected capability first. Surface's existing synchronous owner
and byte connectors do not establish general concurrency, borrowing, host or
asynchronous support. A scoped development run can proceed on delivered features;
it cannot silently become the broad S3 acceptance cohort by omitting a family.

## Normalize a Claude Code receipt

Save Claude Code's `--output-format json` stdout and record the process exit
even when the request fails. From the repository root, run the adapter with
that observed exit and a new output path.

```sh
python3 -m surface.authoring.acceptance.claude_usage claude.stdout.json \
  --process-exit 0 --output /tmp/vive-claude-usage.json
```

The adapter matches each of the four usage categories between the aggregate
and the sole exact `claude-opus-5-5` model row. A missing, malformed or
disputed category becomes `null`. A missing or mixed model identity leaves
all four categories unknown. The normalized `usage` object fits the
accountant's attempt record. Use the independently determined attempt status
and grader result when assembling that record.

Exit 0 means all categories matched. Exit 2 marks incomplete or invalid
evidence. The report includes the raw stdout SHA-256, observed process exit,
reported error flag and known token subtotal. Keep the original stdout with
the run evidence. Claude accounts for uncached input, cache writes and cache
reads in separate buckets. [Claude prompt caching](https://platform.claude.com/docs/en/build-with-claude/prompt-caching#tracking-cache-performance)

## Inspect a GLM gateway receipt

Save the exact response body from one nonstreaming Chat Completions request and
its observed process exit. An interrupted request without a response body uses
an empty receipt. The inspector reads these files offline.

```sh
python3 -m surface.authoring.acceptance.glm_receipt response.json \
  --process-exit 0 --output /tmp/vive-glm-receipt-check.json
```

Exit 0 means the gateway reported the expected model and one terminal choice,
the prompt and completion counters add to the reported total, and each
reported detail fits its respective parent. Exit 2 records missing or invalid
evidence. An unavailable or disputed counter is `null`. The report includes the
receipt digest and observed process exit. Determine request and task success
separately from the counter checks.

For the expected model and a terminal choice, the report records the SHA-256
of a nonblank printable ASCII `system_fingerprint`. The digest lets readers
compare receipts without copying arbitrary response text into the report.
Missing or malformed fingerprints stay `null` and do not change the counter
verdict. Neither the model label nor the fingerprint attests backend identity.
The inspector keeps cache and reasoning details in the gateway's vocabulary;
it does not assign disjoint accountant categories.

## Accounting rules

| Situation | Required disposition |
| --- | --- |
| A failed request, timeout or repair consumed known tokens | Charge those tokens, including on an ultimately unsuccessful task |
| A usage field is unavailable | Retain known subtotals as lower bounds; complete-task ratios remain undefined |
| A treatment accepts no tasks | Cost per accepted task and its ratio are undefined; the condition fails |
| A task was interrupted or never started | Keep an explicit unfinished row; do not call the cohort complete |
| Core succeeds and Surface fails | Retain the paired regression and fail the conservative sample success condition |
| One model configuration loses | Report it separately; pooling another model cannot make the sample condition pass |
| Source is only a fragment or generated Core | Refuse the declared authored-source accounting scope |
| A planned row is missing or duplicated | Refuse malformed evidence; do not reduce the denominator |

For each model, sum provider-metered uncached input, cache creation input,
cache read input and output exactly once. The provider adapter must establish
that these normalized categories are disjoint. Report any reasoning breakdown
separately when already included in output. Model-visible tools/retrieval are
already charged through requests; visible-text tokenizer counts are a separate
instrument, never another addition to metered usage. Automatic source rewriting
is a repair and remains in the record.

Report source and provider ratios for successful pairs, alongside all attempts,
first successes, final successes, per-family rows and
`sum(all consumed tokens) / accepted tasks`. For the registered finite sample,
the accountant requires every model to meet all of these conditional checks:

- Complete metering and finished planned tasks, with no attempt after success.
- The explicitly registered success floor in both treatments; at least one
  accepted pair in every family; no Core-only success.
- Median matched-source ratio at most 0.50 in each registered tokenizer.
- Median matched-provider ratio and failure-inclusive cost ratio at most 0.50.

These are finite sample checks. They do not prove population non-inferiority,
confidence, semantic equivalence or language quality. The registration must
separately define uncertainty reporting, budget compliance, fairness and
independent behavior qualification. Both minimum ratios remain prerequisites,
and improvement must continue beyond them.
An aggregate condition can pass while one family uses more tokens or no repair
task succeeds in either language. Inspect the family/mode rows and preregister
any additional success requirements; the accountant does not silently add a
universal per-family efficiency threshold. `first_success` means first-attempt
behavior acceptance, not independent parse/semantic milestone counts.

## Record and invocation

The input contains `registration` and `records`. A registration names:

- `schema_version: 1`, `tasks` with unique `id`, `revision`, `family` and `mode`.
- `revision`, `grader_revision`, and `treatment_revisions` for both languages,
  using complete 40-character Git revision labels.
- `models`: unique IDs referring to complete pinned configuration records.
- `source_tokenizers`: IDs referring to named/versioned tokenizer records.
- `repetitions`, `minimum_accepted_per_treatment`, and
  `source_scope: "complete-authored-closure"`.

Families are `scalar`, `collections`, `resources`, `concurrency`, `foreign` and
`maintenance`; modes are `generation` and `repair`. Each planned
model/repetition/task/language tuple has exactly one record. A record includes
matching `registration_revision`, `task_revision`, `grader_revision` and
`treatment_revision` labels, `finished`, an ordered `attempts` list and accepted `source_tokens` for every
registered tokenizer. Each attempt has `status`, `accepted` and `usage` with
`input`, `cache_create`, `cache_read`, `output` integers or explicit `null`.
Statuses are `submitted`, `timeout`, `provider-error`, `interrupted`.
Source counts cover the complete task-specific authored closure and required
adapters, under the registered cold/reuse library policy.
Matching declared revisions rejects mechanically stale labels; it does not
attest the commit exists, the executed files were clean or a provider was the
claimed model. Independent provenance checks remain required.

```sh
.venv/bin/python surface/authoring/acceptance/accounting.py cohort.json \
  --output /tmp/vive-accounting-new.json
.venv/bin/python -m unittest surface.tests.component.test_acceptance_accounting
```

Output must be a new path. A zero exit means the arithmetic record was valid;
inspect the conditional checks separately. Malformed evidence exits 2, with an
explicit invalid-evidence report where possible. No model call, compilation,
network access or modification of the input occurs.
The CLI rejects duplicate JSON keys and nonfinite constants instead of
silently choosing a value. The accountant checks the supplied row count,
registration membership and unique row keys without allocating the full
planned grid. Registration-only checks still report the planned count
before any evidence is collected.

Fraction-based comparisons decide the conditions exactly. Displayed numeric
ratios are approximate; `exact_rationals` retains each numerator/denominator by
JSON-pointer path. A ratio too large for a floating display is `null` there but
keeps its exact record. Undefined costs have no exact ratio entry.

Tests use synthetic counts and independently written literal answers. Their
half-ratio examples are arithmetic fixtures, not measurements of Vive or a model.
Native qualification, runtime/compile costs, complete deployment comparisons
and established-language baselines retain their separate gates.
