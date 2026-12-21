# Compare the cost of authoring Surface and Core

For the same task and model, how many source tokens does an accepted Surface
solution need, and how many provider tokens did the agent spend getting there?
The [accountant](accounting.py) compares Surface with independently handwritten
Core. It reads saved records offline and charges failed attempts and repairs to
the treatment that incurred them.

The [token-efficiency target](../../TOKENS.md) is open. The six-task
[generation](../agent-pilot/README.md) and [repair](../agent-pilot/repairs/README.md)
pilots use published tasks. A held-out study still needs a frozen roster,
qualified graders and audited metering under the [draft protocol](REGISTRATION.md).
[Tracking issue](https://github.com/vive-code-lang/vive/issues/76)

## Try the accountant offline

From the repository root with Python 3.11+, write the [synthetic test
fixture](../../tests/component/test_acceptance_accounting.py) to a temporary
directory. Each CLI writes to a new output path, so keep the input and outputs
separate.

<!-- vive:run -->
```sh
sample=$(mktemp -d)
python3 - "$sample" <<'PY'
import json, sys
from pathlib import Path
from surface.tests.component.test_acceptance_accounting import fixture

registration, records = fixture()
root = Path(sys.argv[1])
(root / "registration.json").write_text(json.dumps({"registration": registration}))
(root / "cohort.json").write_text(json.dumps({"registration": registration, "records": records}))
PY
python3 -m surface.authoring.acceptance.accounting "$sample/registration.json" \
  --registration-only --output "$sample/plan.json"
sha=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["registration_sha256"])' "$sample/plan.json")
python3 -m surface.authoring.acceptance.accounting "$sample/cohort.json" \
  --frozen-registration "$sample/registration.json" --registration-sha256 "$sha" \
  --output "$sample/report.json"
cat "$sample/plan.json"
```

Expect 96 planned records from 24 tasks, two model configurations, one
repetition and two languages. In `report.json`, each synthetic model spends
240 Surface tokens and 480 Core tokens on 24 accepted tasks per language.
The cost per accepted task is 10 versus 20 tokens. The conditional sample
check passes at a ratio of 0.50. `language_acceptance_established` is always
`false` because the accountant relies on supplied costs and grader decisions.

### Does the result depend on one task?

For each model, inspect `leave_one_task_out` by omitted task ID. Each entry
removes both languages and every repetition of that task. Compare the
remaining matched source and provider medians with the failure-inclusive
cost ratio. `ratios_at_most_half` uses exact fractions, not rounded display
values. A change from the full sample flags a result sensitive to that task.
The synthetic example leaves 23 accepted pairs at 0.50 for every omission.

Incomplete accounting or a protocol violation makes the model's diagnostic
`null`. Omissions never change the full sample gate, reapply a success floor
to a smaller sample, or authorize dropping a task. This sensitivity check is
not a confidence interval or a substitute for registered uncertainty analysis.

### Estimate uncertainty across tasks

To opt in **before freezing** the registration, include
`"paired_bootstrap": {"method": "family-task-v1", "seed": 17}`. Choose a
nonnegative integer seed in advance and record the Python version. The
accountant uses Python's `Random(seed).choice` in family and registration
order. Each of 2,000 draws samples with replacement the original number of
tasks in each family. Both languages, all repetitions and all models use
the same task selections. Each model gets separate results.

Read `paired_bootstrap` for nearest-rank 95% percentile intervals (sorted
ranks 50 and 1950) for the matched medians, failure-inclusive ratio and
Surface minus Core acceptance rate. If even one draw has an undefined
metric, its interval is null with an `undefined` count. A missing plan or
incomplete accounting gives no bootstrap result. These estimates condition
on the observed family mix. Small families or identical outcomes can give
zero-width intervals. They do not certify population effects, compensate
for unrepresentative tasks or alter the sample gate.

## Before a real cohort

Follow the [registration protocol](REGISTRATION.md) to qualify both treatments
against independent oracles, freeze the study and document how the provider
meters usage. Keep held-out inputs and original receipts in a private study
directory outside the checkout. Vive releases are public. After the study,
follow the [evidence guide](../../../docs/artifacts/README.md) to publish
reviewed materials. In the commands below, set `study` to your study directory
and `process_exit` to the exit status recorded for the request whose receipt
you are inspecting.

Write `registration.json` with a top-level `registration` object. Use the same
object in the final cohort file.

| Registration field | Value |
| --- | --- |
| `schema_version`, `source_scope` | `2`, `"complete-authored-closure"` |
| `revision`, `grader_revision`, `treatment_revisions` | 40-character lowercase Git revisions for the plan, grader and each of `surface` and `core` |
| `tasks` | At least 24 tasks with unique `id`, Git `revision`, `family` and `mode`. Cover `scalar`, `collections`, `resources`, `concurrency`, `foreign` and `maintenance`. Include both `generation` and `repair`. |
| `models`, `source_tokenizers` | Two or more unique IDs in each list. Record the model settings and tokenizer versions they identify in the frozen plan. |
| `repetitions`, `minimum_accepted_per_treatment` | Positive integers. The success floor applies to each language within each model, across all tasks and repetitions. |
| `max_attempts_per_task` | Positive integer. Each model, language, task and repetition gets this many attempts, including the initial request and any failures or retries. |

Version 1 did not require a machine-checked attempt limit. Replay an older
study with its pinned accountant; do not edit its frozen registration or infer
a limit from observed attempts. Choose the limit before freezing a new study.

```sh
python3 -m surface.authoring.acceptance.accounting "$study/registration.json" \
  --registration-only --output "$study/plan-check.json"
```

Exit 0 confirms the structure. Compare `tasks_by_family` and `planned_records`
with the reviewed roster. Verify the actual Git objects, model settings,
grader behavior and library access before collecting the first attempt. The
two treatment IDs are fixed. A comparison across additional policies or
cold/reuse conditions needs distinct condition identities in its design.

Keep the reviewed `registration.json` separately from the cohort. Save the
`registration_sha256` from `plan-check.json` in an independently retained
record. At accounting time, take the expected digest from that record, not
from the cohort under review.

The commitment is SHA-256 of the **registration object only**, not its file
bytes, wrapper, or attempt records. For a decoded registration `r`, the bytes
are Python 3's `json.dumps(r, sort_keys=True, separators=(',', ':'),
ensure_ascii=False, allow_nan=False).encode('utf-8')`, without a newline.
This sorts object keys at every level and preserves array order, JSON types
and all fields, including study-specific policy and model settings. String
escapes and whitespace do not affect identity; strings are not Unicode
normalized. Duplicate keys, lone surrogates in a commitment and nonfinite
numbers are invalid. Integer tokens stay integers; tokens with a fraction
or exponent stay floats (`1` differs from `1.0`, which matches `1e0`).
Zero signs are normalized within each type. A decimal **in a commitment**
must retain its exact decimal value when read as a float and printed with
Python's `repr`; use a string for a setting needing more precision. This
precision check does not apply to attempts or to unpinned final accounting.

## Normalize a Claude Code receipt

Save the exact stdout from `claude --output-format json`, including on process
failure. Run the [adapter](claude_usage.py) once per receipt, using a new
output filename for each attempt.

```sh
python3 -m surface.authoring.acceptance.claude_usage "$study/claude.stdout.json" \
  --process-exit "$process_exit" --output "$study/claude-usage.json"
```

The adapter reconciles aggregate counters with the sole model row for
`claude-opus-5-5` and checks its canonical name. Copy `usage` into the attempt
record. Each missing or disputed category is `null`. A model mismatch leaves
all four categories unknown. The report keeps the stdout digest, process exit,
reported error flag and known subtotal. Exit 0 means the meter is complete,
even if the request failed. On exit 2, check `audit_reasons` in the saved
report or stderr for a file error. [Claude cache accounting](https://platform.claude.com/docs/en/build-with-claude/prompt-caching#tracking-cache-performance)

## Inspect a GLM gateway receipt

Save the body of one nonstreaming Chat Completions response. If the request
ended before delivering a body, pass an empty file to the [inspector](glm_receipt.py).

```sh
python3 -m surface.authoring.acceptance.glm_receipt "$study/response.json" \
  --process-exit "$process_exit" --output "$study/glm-check.json"
```

Exit 0 confirms the reported model `vllm/GLM-5.3-NVFP4`, one terminal choice,
consistent prompt/completion totals and individual cache and reasoning counts
within their parent totals. The report keeps the process exit, receipt digest
and digest of any usable reported fingerprint. On exit 2, inspect
`audit_reasons` for missing or inconsistent evidence, or stderr for a file
error. Disputed counts stay `null`.

The inspector returns gateway counters in their original categories. Before
mapping them to accountant `usage`, establish which categories overlap by
matching the CLI and gateway receipts for the same request. A shared
fingerprint alone cannot correlate requests or attest backend identity. See
the [gateway probe](REGISTRATION.md#direct-gateway-development-probe-2026-11-24).

## Compare paired GLM meters

Use the [offline comparison](glm_pairs.py) only for a single gateway
request per CLI observation. It makes no requests. In a private directory
outside the checkout, retain `generation.json`, `repeat.json`, `repair.json`
and `interruption.json` as exact gateway bodies, including an empty file
if no final receipt arrived. Keep raw CLI events separately.

Each operator supplies a JSON object (`cli.json` or `gateway.json`) keyed by
`generation`, `repeat`, `repair` and `interruption`. Each row needs the
integer `process_exit`, resolved `model`, exact `version` of that side and
`request_sha256` computed independently from the same gateway-confirmed
correlation key. Do not use a backend fingerprint, task ID or matching
token totals as the key. Each gateway row also needs `receipt_sha256` of
the exact response bytes. Each CLI row needs `counters` with `input_tokens`,
`cached_input_tokens`, `cache_write_tokens`, `output_tokens` and
`reasoning_output_tokens`. Transcribe the observed counts without adding
breakdowns or subtracting cache hits. Use null for unavailable counts.

```sh
python3 -m surface.authoring.acceptance.glm_pairs "$study/pairs" --output "$study/comparison.json"
```

Exit 0 requires four distinct pairs, stable versions, a cold generation,
a repeat cache hit and matching counters even on interruption. Exit 2
means missing, disputed or unusable evidence. Inspect `unknown` and
`disputed` in each valid pair's report. Structural errors reject the input
before writing. Agreement tests a specific interpretation of the CLI
counters; it cannot authenticate the operator records, prove disjoint
categories or authorize a study. Do not use the output as accountant usage.

## Plan paired runs

For a new study, set `"paired_order": "alternating-v1"` inside `registration`
**before** freezing it. Preserve model and task array order. With the
independently saved commitment in `sha`, start at pair zero:

```sh
python3 -m surface.authoring.acceptance.accounting "$study/registration.json" \
  --registration-sha256 "$sha" --schedule 0 24 --output "$study/page-0.json"
```

The reader emits up to 24 complete pairs in `records`. Ask for 1 to 256
pairs at a time. Resume at `next_pair` with a fresh output path until the
cursor is null. Each model runs all repetitions in order, each repetition
visits all tasks in order, and each task has two adjacent rows. Surface goes
first when the sum of zero-based model, repetition and task indices is even;
Core goes first otherwise. Keep the same attempt limit on both sides.

Concatenate the pages' records in order. Populate the rows as attempts
finish; do not drop interrupted or unstarted rows. The accountant rejects
reordering for this policy. Older plans without the field remain unordered.
The schedule never starts a model. Check actual chronology independently
against provider receipts; a correctly sorted tape cannot establish it.

## Record and invocation

In `cohort.json`, add a top-level `records` list beside `registration`.
Create exactly one row per `model`, zero-based `repetition`, `task` ID and
`language`. The [fixture](../../tests/component/test_acceptance_accounting.py)
shows a complete row.

- Copy the matching `registration_revision`, `task_revision`, `grader_revision`
  and `treatment_revision` from the frozen plan.
- Set `finished` to `false` for an interrupted or unstarted task. Record an
  empty `attempts` list for an unstarted task. A finished task can fail.
  If the last attempt was `interrupted`, the task is unfinished even if
  its token counts are known. A contradictory `finished: true` records a
  protocol violation and blocks the sample gate. A completed retry within
  budget can finish the task. Charge both requests and keep any unknown
  usage from the interruption.
- Keep attempts in order, including automatic rewrites and repairs. Each
  attempt has a `status` (`submitted`, `timeout`, `provider-error` or
  `interrupted`), a Boolean `accepted` from the independent behavior grader
  and a `usage` object. Stop after the first accepted submission.
- Record `input` (uncached), `cache_create`, `cache_read` and `output` as
  disjoint nonnegative token counts. Use `null` for unknowns. Retrieval and
  tool text already included in requests, and reasoning already included in
  output, count once.
- For an accepted solution, put a count for every registered tokenizer in
  `source_tokens`. Count the complete task-specific authored source and
  required adapters under the registered library policy. Count handwritten
  Core directly. Keep source counts separate from provider usage.

```sh
python3 -m surface.authoring.acceptance.accounting "$study/cohort.json" \
  --output "$study/report.json"
```

Exit 0 means the record is valid for accounting. Missing planned rows,
duplicate identities, mismatched revisions, duplicate JSON keys and nonfinite
constants yield exit 2 with `status: invalid-evidence` when a report can be
written. Read `error` to locate the defect.

To compare against the reviewed plan as well, set `registered_sha256` to the
independently saved digest and write a new report:

```sh
python3 -m surface.authoring.acceptance.accounting "$study/cohort.json" \
  --frozen-registration "$study/registration.json" \
  --registration-sha256 "$registered_sha256" --output "$study/compared-report.json"
```

`--frozen-registration` requires a separate file containing only the
`registration` member. Exit 0 with `frozen_registration_match: true` means
the two complete registrations match, even in fields the accountant does
not interpret. `--registration-sha256` also checks the expected 64 lowercase
hex digits; it cannot substitute for the file. A different registration or
digest is invalid evidence (exit 2). Without the digest, the two files are
still compared but `expected_sha256_checked` is `false`. Without either
flag the final report checks only the supplied cohort, as before.

A match does not establish when or by whom the plan was frozen, independent
authorship, or the authenticity of the attempts. Changing attempts alone
can change the numerical gates without changing the registration digest.

## Accounting rules

Read `models[].conditions` to see which check failed for each configuration.
`conditional_sample_gate` requires all checks to pass for every model.

| Check | What must hold within one model |
| --- | --- |
| Complete accounting | Every planned task finished, every attempt has all four usage counts, no row exceeds `max_attempts_per_task` and no attempt followed acceptance. |
| Success | Both languages meet the registered floor, each family has at least one jointly accepted pair and Surface succeeds wherever Core succeeds. |
| Source cost | The median Surface/Core ratio over jointly accepted pairs is at most 0.50 for each source tokenizer. |
| Provider cost | The median ratio over jointly accepted pairs and the failure-inclusive ratio are each at most 0.50. |

An over-budget row stays in the report with all observed costs and grader
decisions, even a success on the extra attempt. Its `protocol_violations`
entry makes the sample gate fail; exit 0 still means the tape was readable
and valid for accounting. Token and time budgets require separate audits.

For the failure-inclusive ratio, divide **all tokens spent / tasks accepted**
for Surface by the same quantity for Core. In the synthetic example, changing
one Surface submission to a failure leaves the paired median at 0.50. The
failure-inclusive ratio rises to `(240 / 23) / (480 / 24) ≈ 0.522` because
the failed request still consumed tokens. With unknown usage, the known
subtotal is a lower bound. With incomplete metering or zero acceptances, the
cost per accepted task is undefined.

Inspect `families`, `modes` and `pairs` for variation hidden by medians.
`first_success` counts first-attempt behavior acceptances. The exact ratios in
`exact_rationals` use JSON-pointer paths and decide the numerical checks.
An undefined ratio has no exact entry. A defined ratio too large for a float
has a `null` display and an exact entry. Report uncertainty, behavior and
budget compliance as specified in the [protocol](REGISTRATION.md).

After changing the accountant or a provider adapter, run the offline checks
from the repository root.

```sh
python3 -m unittest discover -s surface/tests/component -p 'test_acceptance_*.py'
```
