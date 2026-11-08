# What an agent actually spent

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

The separate [six-pair repair cohort](repairs/README.md) is now complete. All
first repairs pass, but Surface consumes 20,574 provider tokens versus Core's
19,452. The 5.8% total-cost loss remains visible beside this generation result;
shorter source has not established cheaper complete agent tasks.

This generation cohort cannot estimate repair cost from zero repairs. Extend to the implemented
resource/vector and module paths, preserving the existing vector loss and all
task-specific adapters. Measure contract retrieval and maintenance, not only
new files. Compare additional model configurations and fresh task families before
the held-out S3 gate. No single six-pair sample supports a confidence interval
about the whole population of programming tasks.

The scalar sources show repeated public-contract overhead; the provider counts
also show that reasoning and context can dominate the final source. Shortening
punctuation alone cannot explain or guarantee the observed whole-request saving.
Use the breakdown to test bounded contract/inference improvements, while keeping
nominal distinctions, checked arithmetic and Core admission intact.

## Reproduce the machinery

Read the [frozen protocol](PROTOCOL.md), [Surface primer](surface.md) and
[Core primer](core.md). Build coherent Core tools, install the pinned
`surface/authoring/requirements.txt`, then qualify in a fresh directory:

```sh
.venv/bin/python surface/authoring/agent-pilot/qualify.py \
  --artifacts /tmp/vive-agent-qualification --lake /path/to/pinned/lake \
  --core-tools-built-from FULL_BUILD_COMMIT
.venv/bin/python surface/authoring/agent-pilot/run.py \
  --artifacts /tmp/vive-agent-cohort --lake /path/to/pinned/lake \
  --claude /path/to/claude --core-tools-built-from FULL_BUILD_COMMIT \
  --qualification /tmp/vive-agent-qualification/qualification.json
```

Model requests can incur provider costs. The protocol allows three submissions
per task/language, 900 seconds and the client USD 2 API-budget setting per request;
actual consumed usage is retained. `--resume` accepts unchanged relevant source
after unrelated commits, but refuses an orphaned request or interrupted grading
instead of pretending an unknown cost was zero. A new run is a new observation,
not a reproduction of stochastic model outputs.
