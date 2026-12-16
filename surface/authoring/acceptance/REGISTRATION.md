# Register before generating

**Draft protocol.** The held-out study asks whether agents can solve the same
tasks with the same guarantees using at most half as many tokens in Surface
as in handwritten Core. The [token target](../../TOKENS.md) covers both the
finished source and the work it took to produce it. This directory contains
the protocol and [accounting tools](README.md). The evaluation owners still
need to select, qualify and freeze the private tasks for [issue #76](https://github.com/vive-code-lang/vive/issues/76).

## Capability and oracle readiness

Shahzad / Surface and the joint evaluation owner should commission an
independent task author and grader owners to qualify at least 24 fresh tasks,
starting with four in each family and including generation and repair.
Choose inputs and expected observations before seeing token counts. Use the
public examples to identify the required capabilities. Keep the study tasks
and hidden answers with the grader owners.

| Family in the registration | What a grader should exercise | Where to check the supported behavior |
| --- | --- | --- |
| `scalar` | Domain boundaries, checked arithmetic, branches, nominal types and helper calls | [Value representation](../../spec/SPEC.md#vc-001) |
| `collections` | Build a collection, refuse an allocation, relocate elements and account for each owner at exit | [Aggregate types and allocation](../../spec/SPEC.md#vc-007) |
| `resources` | Exercise success and failure after a partial effect, wrong-instance use and fallible cleanup. Include SSH among the protocols reviewed. | [Ownership rules](../../spec/SPEC.md#vc-004) and [resource coverage](../../RESOURCES.md) |
| `concurrency` | Check who owns each input at launch refusal and after join, which accesses overlap, and when work ends after cancellation | [Joined workers](../../spec/SPEC.md#vc-008) and [cancellation](../../spec/SPEC.md#vc-009) |
| `foreign` | Verify host permissions, byte windows, malformed results, aliasing and what becomes visible to the caller. Include discovery of the required host contract. | [Host calls](../../spec/SPEC.md#vc-013) |
| `maintenance` | Edit a caller after an imported contract changes, reject a stale edit and verify the repaired behavior | [Checked editing](../../EDITING.md) |

For each task, choose an implemented [CPU profile](../../spec/SPEC.md#typed-cpu-programs)
that both treatments can exercise. Write the Surface and direct Core
controls independently. Give both the same libraries and host capabilities.
Review the handwritten Core control for avoidable work. Keep generated Core
as a compiler product.

Run both controls through admission, reference execution and the applicable
native profiles. Then give the grader deliberately wrong programs. For
example, a cleanup test should reject a program that returns the correct
value but releases the wrong resource. Check that the grader catches
incorrect results, guards, ordering and ownership as applicable. Record
missing capabilities before starting the cohort. A smaller development study
can exercise the delivered subset under its own name.

## Metering readiness

Use prompts outside the held-out roster to exercise generation, repetition,
repair and interruption. Retain the exact response and process exit for
each request. Establish which counters are disjoint before adding them.
For example, if output already includes reasoning, record reasoning as a
breakdown. An interrupted request with no final meter has unknown usage.
Retain every known subtotal.

- For Claude Code, run a live preflight with the intended configuration and
  [normalize the saved receipt](README.md#normalize-a-claude-code-receipt).
  Check that the aggregate and the selected model agree on uncached input,
  cache creation, cache reads and output.
- For GLM, the CLI operator and gateway operator must capture both views of
  **the same request** for cold, cached and interrupted calls. Record the resolved model, exact
  versions and a correlation key confirmed by the gateway. Use the
  [receipt inspector](README.md#inspect-a-glm-gateway-receipt) to check the
  reported counters, then reconcile their meanings before assigning them to
  accountant fields. Publish the reconciliation and retain raw keys and
  headers privately. Use complete pairs to establish the mapping.

For the limits observed with earlier configurations, see the
[November 2026 probes](#provider-probes-in-november-2026).

### Local inference without cross-request reuse

For each model, capture non-roster requests independently at the runner
and the sampler. Disable persistent cache reuse and speculative decoding.
Capture the actual templated prompt IDs and all committed sampled IDs in
order, including hidden reasoning and stop tokens when sampled. Do not
re-tokenize displayed text. For interruption, cancel after at least one
token, then wait for the sampler's terminal accounting record. A client
disconnect or a one-token output limit does not establish cancellation
coverage. If the final count is unavailable, retain the observed prefix
and mark the stream unsettled. Do not enter a zero or discard the attempt.

Keep both JSON files private: token IDs can reveal source text. Run
`python3 -m surface.authoring.acceptance.local_pairs PRIVATE_DIR --output NEW_REPORT`
from the repository root. The [reader](local_pairs.py) expects:

- `runner.json` and `meter.json` with `role` equal to the file stem,
  `persistent_cache` and `speculative` false, and a `pins` object with
  lowercase SHA-256 digests for `weights`, `tokenizer`, `template`,
  `backend` and `settings`. Include decoding and runtime options in settings.
- `cases` keyed by `generation`, `repeat`, `repair` and `interruption`.
  Repeat the same prompt in a fresh request. Repair must change the prompt.
  Each capture records the common unique `request_sha256`, `prompt_ids`
  and `sampled_ids` integer lists, Boolean `settled`, and runner process
  `exit` (nonzero only for interruption).

Exit 0 requires exact agreement and final counts. Exit 2 indicates invalid
inputs or incomplete evidence. When a comparison is incomplete, the report
keeps both observed counts and withholds usage for that case. Review capture
independence and sampler settlement separately. Agreement alone cannot prove
either, qualify a model, or establish an authoring result.

### What the scalar guidance receipts establish

In the [length-matched scalar study](../../tests/editing/typed-draft/README.md#length-matched-scalar-comparison-registration-not-a-model-result),
all 22 Claude processes exited 0. Each response's four aggregate counters
agreed with its sole model row, whose key and canonical name both identified
`claude-sonnet-4-6`. In total: 44 uncached input, 23,736 cache creation, zero
cache read and 319 output tokens. Zero cache reads do not exercise a cache hit.

The [collector](https://github.com/vive-code-lang/vive/blob/5ed5d960cffbfb28a78bd237bebeffb1178abc53/surface/tests/editing/typed-draft/check.py) retained both counter
objects from the same response, not the exact CLI stdout. The acceptance
adapter requires that stdout and is pinned to `claude-opus-5-5`. None of the
22 rows qualifies as an adapter input or a held-out Surface/Core pair. Do not
recreate the envelope or rerun the scalar study. For the intended configuration,
the Claude operator should first look for retained original stdout and its
recorded exit. If unavailable, only an authorized non-roster preflight can
supply them: redirect each invocation's stdout directly to a new private file,
record its exit before running the adapter, and retain partial or empty files
on interruption. A successful Claude check does not reconcile GLM.

## Freeze the experiment

Before the first held-out request, record the following in the reviewed
registration.

| Decision | What to pin |
| --- | --- |
| Tasks and graders | Git revisions and paths for tasks, hidden tests, handwritten controls, treatment builds, library contracts, primers, tools and graders. Specify what the model can retrieve. Keep answers and controls outside its context. |
| Models and tokenizers | At least two distinct model configurations and two named, versioned source tokenizers. Record provider, model, settings, effort, CLI/API versions and the observable backend version. Disclose residual model drift. |
| Run order and budgets | Repetitions, deterministic ordering that alternates which treatment goes first within pairs, the same `max_attempts_per_task` for both languages, token and time budgets, stopping rules and success floors. Count every request against the attempt limit, including failures. |
| Setup and reuse | Define cold setup and finite reuse counts. Charge task-specific source, declarations and adapters to the side that needs them. Report shared library implementation and API exposure consistently. An adapter may expose a contract. The authored program must perform the task. |
| Analysis | Define success and non-inferiority criteria, paired uncertainty analysis and the sampling unit. Repetitions on one task share that task. Report results by model and family. |

For the optional [paired task bootstrap](README.md#estimate-uncertainty-across-tasks),
freeze the method, seed and interpreter before collecting results. Use it
only if resampling tasks within fixed families fits the sampling design.

Run the [registration-only check](README.md#before-a-real-cohort) and review
the planned record count. The checker inspects declared fields. Verify that
the recorded revisions resolve to the reviewed materials and that every
task has a working grader. Keep credentials and private coordination history
outside the study artifacts. Publish reproducible materials after the study
where appropriate.

## Grade before counting a success

Retain every attempt, its exact model-visible context, tool replies,
diagnostics, repairs, process exit and usage receipt. Record first parse,
first admission and first independent behavior success separately. Count a
task as accepted when the grader observes the required values, ordinary
outcomes, modeled traps or faults, externally visible writes, resource
effects and permitted schedules. Identify observations from real adapters
and sanitizers alongside those from scripted models.

Distinguish a language refusal from an invalid host call, compiler defect,
provider error or grader failure. Charge known usage for failures, timeouts
and repairs. If a study defect requires changing a frozen task, grader or
primer, stop the cohort, preserve its attempts and register the corrected
study separately.

## Report without hiding the difficult cases

Audit the records against the original receipts, then [run the accountant](README.md).
Publish the task, family, model, mode and repetition for every planned pair,
including unfinished rows. Show first successes, eventual successes, repairs,
which tasks each treatment solved and any undefined ratios.

For each model, apply the registered success criteria and report the three
Surface/Core comparisons below. Each ratio must be at most **0.50**.

1. Median source ratio across pairs accepted in both languages, for each tokenizer.
2. Median provider-token ratio across those pairs, charging all attempts on each task.
3. Ratio of provider tokens per accepted task. For each treatment, divide
   tokens spent on **all** attempts by its accepted task count. The cost is
   undefined when that count is zero or metering is incomplete.

Report paired uncertainty and the limits of the sampled tasks. S3/G2 stays
open until the registered study meets the token and independent behavior
criteria. Continue improving beyond the minimum. Use separate controls for
compile cost, runtime, safety, deployment size, comparisons with Rust, C++,
Python or Mojo, and S7 application parity.

## Provider probes in November 2026

These development prompts were outside the held-out roster. The
[original metering record](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/surface/authoring/acceptance/REGISTRATION.md#metering-readiness)
retains the commands' observed fields, counts and limitations.

On November 23, Claude Code 2.1.331 and Codex CLI 0.171.0 via `codex-glm`
both returned the expected literal and exited 0. Claude reported
`claude-opus-5-5` and the four fields used by the [pilot](../resource-pilot/provider.py).
The Claude adapter also matched all four retained E05 receipts from the
`e05-supplied-study` asset at `1d63a712d748744b04cb3ba3732c5b0ba9bd0a35`.
The original processes and adapters exited 0. Totals were 3,010 (Surface/full),
3,118 (Core/full), 3,157 (Core/focused) and 3,575 (Surface/focused).
The [study summary](../resources/maintenance/results/study-01.json) records
the counts and asset digest. Three Claude probes on November 24 ended with
credit-balance errors (process exit 1, adapter exit 2, all categories unknown).

Three fresh GLM CLI sessions produced exact JSON arrays. Generation and repeat
requested integers 1–128, and repair requested 1–129 after feedback about
length. The CLI omitted the resolved model. A separate interrupted session
emitted `turn.started` and exited 1 on SIGINT before `turn.completed`, leaving
usage unknown.

| CLI probe | Exit | Input | Cached input | Cache write | Output | Reasoning output |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Generate | 0 | 90,132 | 87,898 | 0 | 267 | 8 |
| Repeat the same prompt | 0 | 90,132 | 90,132 | 0 | 286 | 27 |
| Repair the requested length | 0 | 90,149 | 87,898 | 0 | 271 | 10 |

### Direct gateway development probe, 2026-11-24

The gateway reported `vllm/GLM-5.3-NVFP4` on four completed requests. The
generation prompt included a fixed 760-record prefix and requested a bare
array of integers 1–128. The repeat used the same prompt and repair requested
1–129. Extra content made the repeat and repair fail the exact JSON check
even though their usage counters passed inspection.

| Request | Process exit | Inspector exit | Exact result | Prompt | Completion | Total | Cache read | Cache create | Reasoning |
| --- | ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Literal | 0 | 0 | Pass | 21 | 57 | 78 | 0 | 0 | 50 |
| Generate | 0 | 0 | Pass | 7,094 | 282 | 7,376 | 0 | 6,912 | 23 |
| Repeat | 0 | 0 | Fail | 7,094 | 797 | 7,891 | 6,656 | 256 | 138 |
| Repair | 0 | 0 | Fail | 7,108 | 827 | 7,935 | 6,656 | 256 | 231 |
| Interrupt | 130 | 2 | Unobserved | Unknown | Unknown | Unknown | Unknown | Unknown | Unknown |

The observer interrupted the stream after a chunk without usage and before
the final meter. The resulting receipt was empty. The inspector checked the
four completed bodies and three separate read-only review replies. Each of
the four completed bodies carried a completion `id`, omitted a separate
`request_id` and reported the same `system_fingerprint` digest
(`786879f08487370a393d99f4be43ca62317c355993f929f593902dbf4c3da36a`).
The CLI and gateway probes were different requests. Reconciling their
counters requires paired receipts with a confirmed request identity. The
backend version and disjoint usage categories remained unresolved.
