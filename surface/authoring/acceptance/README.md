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
python3 - <<'PY' > "$sample/cohort.json"
import json
from surface.tests.component.test_acceptance_accounting import fixture

registration, records = fixture()
print(json.dumps({"registration": registration, "records": records}))
PY
python3 -m surface.authoring.acceptance.accounting "$sample/cohort.json" \
  --registration-only --output "$sample/plan.json"
python3 -m surface.authoring.acceptance.accounting "$sample/cohort.json" \
  --output "$sample/report.json"
cat "$sample/plan.json"
```

Expect 96 planned records from 24 tasks, two model configurations, one
repetition and two languages. In `report.json`, each synthetic model spends
240 Surface tokens and 480 Core tokens on 24 accepted tasks per language.
The cost per accepted task is 10 versus 20 tokens. The conditional sample
check passes at a ratio of 0.50. `language_acceptance_established` is always
`false` because the accountant relies on supplied costs and grader decisions.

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
| `schema_version`, `source_scope` | `1`, `"complete-authored-closure"` |
| `revision`, `grader_revision`, `treatment_revisions` | 40-character lowercase Git revisions for the plan, grader and each of `surface` and `core` |
| `tasks` | At least 24 tasks with unique `id`, Git `revision`, `family` and `mode`. Cover `scalar`, `collections`, `resources`, `concurrency`, `foreign` and `maintenance`. Include both `generation` and `repair`. |
| `models`, `source_tokenizers` | Two or more unique IDs in each list. Record the model settings and tokenizer versions they identify in the frozen plan. |
| `repetitions`, `minimum_accepted_per_treatment` | Positive integers. The success floor applies to each language within each model, across all tasks and repetitions. |

```sh
python3 -m surface.authoring.acceptance.accounting "$study/registration.json" \
  --registration-only --output "$study/plan-check.json"
```

Exit 0 confirms the structure. Compare `tasks_by_family` and `planned_records`
with the reviewed roster. Verify the actual Git objects, model settings,
grader behavior and library access before collecting the first attempt. The
two treatment IDs are fixed. A comparison across additional policies or
cold/reuse conditions needs distinct condition identities in its design.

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

## Record and invocation

In `cohort.json`, add a top-level `records` list beside `registration`.
Create exactly one row per `model`, zero-based `repetition`, `task` ID and
`language`. The [fixture](../../tests/component/test_acceptance_accounting.py)
shows a complete row.

- Copy the matching `registration_revision`, `task_revision`, `grader_revision`
  and `treatment_revision` from the frozen plan.
- Set `finished` to `false` for an interrupted or unstarted task. Record an
  empty `attempts` list for an unstarted task. A finished task can fail.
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

## Accounting rules

Read `models[].conditions` to see which check failed for each configuration.
`conditional_sample_gate` requires all checks to pass for every model.

| Check | What must hold within one model |
| --- | --- |
| Complete accounting | Every planned task finished, every attempt has all four usage counts and no attempt followed acceptance. |
| Success | Both languages meet the registered floor, each family has at least one jointly accepted pair and Surface succeeds wherever Core succeeds. |
| Source cost | The median Surface/Core ratio over jointly accepted pairs is at most 0.50 for each source tokenizer. |
| Provider cost | The median ratio over jointly accepted pairs and the failure-inclusive ratio are each at most 0.50. |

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
