# Generating scalar programs in Surface and Core

Surface reduced model consumption in this small public development trial, but
**did not reach the minimum 2x gate**. Both languages solved all six tasks on
their first submission. No repair round was exercised, and this is not evidence
about resources, concurrency, large edits or an unrestricted coding agent.

The corrected cohort ran at `b823d213` using Core tools built at `493e9bd0`,
Claude Code 2.1.311 and the reported `claude-opus-5-5` model at max effort.
Tools, MCP and project customization were disabled for the model. The harness
checked its returned source through real Core admission, the independent
Reference interpreter, Clang O0/O2, GCC O2 and Clang ASan/UBSan. Each language
passed **227 Reference and 908 native input observations**, including refusal
output sentinels. All sanitizer execution logs were empty.

| Task | Surface source tokens | Core source tokens | Surface model tokens | Core model tokens |
| --- | ---: | ---: | ---: | ---: |
| Increasing triangle loop | 69 | 77 | 3,700 | 7,150 |
| Checked subtraction | 30 | 49 | 1,738 | 3,371 |
| Clamp | 51 | 42 | 3,749 | 2,794 |
| Boolean implication | 23 | 49 | 1,937 | 2,439 |
| Piecewise tariff | 66 | 64 | 5,268 | 10,947 |
| Checked helper composition | 42 | 73 | 2,351 | 5,397 |
| **Total** | **281** | **354** | **18,743** | **32,098** |

Source totals agree under pinned `cl100k_base` and `o200k_base`; these are not
Claude's tokenizer. Provider model totals include uncached input, cache creation,
cache reads and output, including reported thinking exactly once. Complete
visible prompts/responses cost 4,041/5,838 cl100k tokens for Surface/Core;
provider usage covers more than that visible text. List-price estimates in the
raw response are not an invoice.

The source ratio of totals is **0.794** and the median paired source ratio is
**0.754**. The model ratio of totals is **0.584** (about **1.71x** efficiency);
the median paired model ratio is **0.517**. All tasks succeeded, so the
failure-inclusive cost per accepted task is 3,123.83 versus 5,349.67 model tokens.
Neither median reaches 0.50. The clamp loses in both source and model consumption;
the tariff loses narrowly in source while using fewer model tokens. Do not hide
these rows or infer a universal speed, size or token benefit.

[Complete corrected evidence](../../../docs/spec/results/surface-agent-pilot-corrected.json)
retains every final response, exact visible message, usage field and observed
value, with reversible deduplication and disclosed local-path normalization.
The reader checks observations and provider accounting in ordinary Python and
under `-O`. Use `--counts` to recount visible text with tiktoken 0.12.0.
Tests remove an observation, change a token count and insert a sanitizer
diagnostic. [Validator](validate.py)

After merging peer compiler changes, the separate [behavior replay](../../../docs/spec/results/surface-agent-pilot-reconciled.json)
at `d7943b2e` with coherent Core tools `2850ab0b` again passes all twelve sources
and exactly matches the original observations. Original model costs and pins
remain unchanged.

## A teaching defect we kept

The first cohort at `0cd92a26` also passed all twelve first submissions, but its
Core primer unnecessarily required dropping scalar locals and omitted compact
refusal propagation. That was not a strong Core teaching setup. Its source
totals were 285/288 Surface versus 445 Core, and provider totals were
16,140 versus 27,478. Those numbers remain
[diagnostic evidence](../../../docs/spec/results/surface-agent-pilot-first.json),
not the comparison to promote. The correction preceded the entire second cohort;
no task, oracle, compiler, budget or Surface primer changed during either run.

Six additional compact handwritten Core controls passed all original cases
before the repeat. They use **361** source tokens versus the historical **453**;
the existing Surface controls still use **286**. The model's corrected Core
programs are smaller still at 354. Keep improving the control instead of freezing
an artificially easy target. These controls and generated candidates are public
development material, never future held-out cases.

## What follows

The [repair cohort](repairs/README.md) starts with defective implementations
of the same tasks. Both languages passed every first repair. Surface required
20,574 provider tokens and Core required 19,452, a 5.8% increase for Surface.
Generation and repair place different demands on the model. In a
[held-out study](../acceptance/REGISTRATION.md), include both tasks and charge
the full cost of getting to an accepted program.

## Reproduce the machinery

[Check the saved requests and scores](../README.md#check-saved-pilot-records)
with Python alone. To test how a new compiler handles the saved submissions,
use the [behavior replay](replay.py). The [grader](grader.py) expects
`/usr/sbin/clang` with ASan/UBSan and `/usr/sbin/gcc`. From the root of
a clean checkout with the [pinned Lean toolchain](../../../core/lean-toolchain)
on `PATH`, build the tools at the revision you want to test.

```sh
./dev build
pin=$(git rev-parse HEAD)
lake=$(command -v lake)
trial=$(mktemp -d)
python3 surface/authoring/agent-pilot/replay.py \
  --record docs/spec/results/surface-agent-pilot-corrected.json \
  --artifacts "$trial/replay" --lake "$lake" --core-tools-built-from "$pin"
```

The replay grades the last accepted source for each task and language without
contacting the provider. Inspect `$trial/replay/replay.json` for the compiler
revision, original model revision, failed stage or twelve passing controls.
The [reconciled replay](../../../docs/spec/results/surface-agent-pilot-reconciled.json)
shows what passed at its recorded revision. New compiler revisions can have
different admission rules.

### Collect a new development cohort

Read the [protocol](PROTOCOL.md), [Surface primer](surface.md) and
[Core primer](core.md). In the same shell, install the pinned counter and
qualify the grader against the handwritten solutions and deliberately
incorrect controls.

```sh
python3 -m venv "$trial/venv"
"$trial/venv/bin/pip" install -r surface/authoring/requirements.txt
"$trial/venv/bin/python" surface/authoring/agent-pilot/qualify.py \
  --artifacts "$trial/qualification" --lake "$lake" --core-tools-built-from "$pin"
```

After a passing qualification, the following command **sends new model
requests** through an authenticated Claude Code CLI. It creates a separate
cohort on the published tasks. Add `--repairs` to start from the
[defective seeds](repairs/PROTOCOL.md).

```sh
"$trial/venv/bin/python" surface/authoring/agent-pilot/run.py \
  --artifacts "$trial/cohort" --lake "$lake" --claude "$(command -v claude)" \
  --core-tools-built-from "$pin" --qualification "$trial/qualification/qualification.json"
```

The protocol allows three submissions per task and language. Each request
has a 900-second timeout and a USD 2 CLI budget setting. Inspect provider
usage for the actual token cost. Use `--resume` with the same cohort directory
and unchanged inputs after an interruption. An orphaned request or incomplete
grade requires inspecting the saved attempt because its cost may be unknown.
