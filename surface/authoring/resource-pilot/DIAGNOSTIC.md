# Resource generation: useful failures, no controlled token result

All six generated clients pass the frozen runtime observations and manual source
review. The experiment does **not** establish a controlled single-model token
advantage: the Surface primer omitted a visibility rule, the Core source screen
excluded one valid release form, and two Core requests reported mixed models.

The cohort used source `bcb62cb0` and Core tools `1431e7cc`, with Claude Code
2.1.311 requesting Opus 5.5 at max effort. Ten requests produced six accepted
clients. They passed **852 Reference and 3,408 native observations**, including
both Surface call strategies, Clang O0/O2, GCC O2 and ASan/UBSan. This is actual
generated-program execution, separate from the earlier grader qualification.
The public tasks and case tapes were unchanged; none is held out.

## What failed and what repaired it

Every first Surface submission used a private sum in an exported signature.
The compiler correctly rejected it with `S_VISIBILITY`. The primer had shown a
private sum example without explaining the public nominal declaration rule.
Each second submission made its result contract public and passed. The actual
diagnostic was the only repair feedback; no human changed the model's source.

The first Core probe omitted `call` on every procedure invocation. Its frozen
source screen refused it before Core admission. A separate check of unchanged
source confirmed the malformed instruction. The next submission passed. This is
distinct from the screen defect: a valid client using only `vector_drop` wrappers
could be excluded because the screen demanded a literal `drop`. Core's independent
wrapper witness passed its supplied 192 Reference / 768 native observations.
Those peer observations are separate from this model cohort. The accepted larger
Core client used a wrapper and also scalar drops, so the coarse screen let it pass.

The source review confirmed actual allocation, push/pop operations, checked
inputs, required cleanup and outcome precedence. It does not prove behavior
outside the finite corpus or native compiler correctness.

## Two accounting views that must not be combined

| Task | Surface requests | Core requests | Surface top-level tokens | Core top-level tokens | Core sum of per-model tokens |
| --- | ---: | ---: | ---: | ---: | ---: |
| Fill/drain application | 2 | 1 | 38,229 | 33,967 | 33,967 |
| Push/pop probe | 2 | 2 | 16,401 | 50,751 | 53,984 |
| Larger-value roundtrip | 2 | 1 | 22,352 | 25,782 | 29,655 |
| Total | 6 | 4 | 76,982 | 110,500 | 117,606 |

All Surface requests report only `claude-opus-5-5`; both accounting views agree.
Core probe attempt 1 and larger-roundtrip attempt 1 report both `claude-opus-5-5`
and `claude-opus-4-8`. Their top-level usage disagrees with the sum of their
per-model fields. Preserve those observations rather than choosing the denominator
that looks best or adding the two views together. Thinking tokens are already
included in output and are not another charge. CLI list-price estimates remain
in the raw metadata; they are not verified invoices.

The top-level totals yield 25,660.7 Surface and 36,833.3 Core tokens per accepted
task, but the model and teaching differences prevent interpreting that ratio as
a controlled language effect. First-pass acceptance was 0/3 Surface and 2/3 Core;
eventual acceptance was 3/3 each. Failed requests remain charged.

Visible exchanges were 10,758/10,743 Surface and 7,213/7,214 Core tokens under
cl100k/o200k. These omit unexposed reasoning and cannot replace provider usage.
Final client sources total 793 Surface tokens plus its 137-token shared bag,
versus 813 generated Core client tokens, on both encodings. Shared Core libraries
are excluded equally from these authored-source figures. Neither is the strongest
handwritten baseline; retain the [qualified source study](../../tests/collections/opaque/accounting/README.md).
The minimum source and whole-agent gates remain open.

## Reproducible record and next run

The [retained diagnostic](../../../docs/spec/results/surface-resource-agent-diagnostic.json)
contains literal prompts/replies, source, failed feedback, both provider accounting
views, commands, observations and manual reviews. Repeated data is reversibly
pooled. Generated C, binaries, process/session identifiers and private paths stay
outside the published artifact. This retention is not another execution.

```sh
.venv/bin/python surface/authoring/resource-pilot/cohort.py \
  --check docs/spec/results/surface-resource-agent-diagnostic.json --counts
.venv/bin/python -m unittest surface.tests.retained_evidence.test_resource_pilot_diagnostic
```

Freeze a new cohort after correcting public-signature teaching and accepting
both valid release forms with a wrapper-only control. Inspect returned model
identity and agreement between usage fields before accepting a controlled result;
stop and retain a request that violates those conditions. Use the documented
per-request option to refuse automatic model switching, preserving a provider
refusal as a refusal. [Claude Code model configuration](https://code.claude.com/docs/en/model-config#ask-before-switching).
Do not silently rerun, rewrite or relabel this cohort.
