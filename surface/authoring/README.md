# Scalar authoring development probe

Use the [Reproduce](#reproduce) commands to rerun this published development
probe. For current authoring evaluation requirements, start with
[TOKENS.md](../TOKENS.md); the historical tasks here are already exposed.

This six-task probe compares complete Surface modules with independently handwritten, idiomatic Core source implementing the same scalar behavior. Tasks are fixed in `tasks.json` before token counting. It is an engineering probe by one implementer, not a blind authoring study, a held-out corpus or a whole-agent cost result.

Each source must pass independent mathematical/literal expectations through actual Core reference and native C execution. Both sides use the callable word interface. Every failure must preserve the result pointer; Bool false is a successful result containing zero. Task-specific declarations, checks and helpers count toward source cost. Generated Core is retained for debugging and never used as the direct-Core authoring baseline.

Count the full UTF-8 source, including module/import declarations and formatting, with pinned `tiktoken` using both `o200k_base` and `cl100k_base`. Report each task, medians of paired ratios, total source counts and every rejected or failed case. Do not select only favorable tasks. No source ratio passes S3 by itself; prompts, schemas, diagnostics, repairs and unsuccessful attempts remain necessary for the later agent study.

Use the same algorithm on both sides. The direct-Core control may exploit proved bounds, existing conditional instructions and private procedures; it must not retain avoidable guards or temporaries merely to make Surface look shorter. Any control repair remains in Git history. The programs are scalar kernels; resource, concurrency, host-view and application findings require different tasks.

The initial task set covers a reduction loop, checked subtraction, a boundary clamp, Boolean implication, a piecewise tariff and repeated checked helper calls. Whole-module and optional repeated-use costs must be reported separately. No external helper, generated wrapper or type-prelude cost may disappear from one side's accounting.

The protocol and candidate sources are development material. Published tasks and expectations must not later be presented as unseen evaluation cases. See [the complete measurement protocol](../TOKENS.md) and [independent testing requirements](../TESTING.md).

## Measured development result

The later [model-driven generation pilot](agent-pilot/README.md) now measures
actual request consumption and independently checks every candidate. Its
corrected strong-Core cohort uses 281 versus 354 source tokens and 18,743 versus
32,098 provider tokens, with all twelve first submissions passing. Both minimum
gates remain open. The historical source-only experiment below keeps its original
controls and pins; newer compact Core controls use 361 rather than 453 tokens.

The first run passes 227 inputs through both Core references and four native routes (Surface/Core, each at `-O0` and `-O2`). Both pinned tokenizers return the counts below. [The raw report](../../docs/spec/results/surface-authoring.json) retains inputs, observed outcomes, tool versions and Git provenance.

| Task | Surface tokens | Handwritten Core tokens | Surface / Core |
| --- | ---: | ---: | ---: |
| Triangle loop | 71 | 87 | 0.816 |
| Checked difference | 32 | 61 | 0.525 |
| Clamp | 51 | 51 | 1.000 |
| Boolean implication | 25 | 59 | 0.424 |
| Piecewise tariff | 66 | 79 | 0.835 |
| Checked helper composition | 41 | 116 | 0.353 |

The median paired ratio is **0.670**, about **1.49x efficiency**. The minimum 2x floor is **not met** on this small development set. Complete source totals are 286 Surface and 453 Core tokens; the ratio of totals is a separate statistic from the median paired ratio. Short kernels can spend as much on source contracts as Core spends on their complete instruction bodies. Structured control and repeated helper calls help, but they do not establish a universal saving. Preserve the controls while investigating declaration overhead and whole-task costs.

Selective API retrieval on the 21-export regression module returns 97 output tokens for `inferred_compose`, compared with 539 (`o200k_base`) or 538 (`cl100k_base`) for all exports. The selected response retains its numeric contract and fingerprint. This measures CLI response size only; request envelopes, cache state and total model work are excluded, so it is not a whole-agent result.

## Reproduce

Build Core's pinned `vive`/`nativeC` executables, then use an environment with the optional counter:

```sh
.venv/bin/pip install -r surface/authoring/requirements.txt
.venv/bin/python surface/authoring/run.py --artifacts /tmp/vive-scalar-pilot --report /tmp/vive-scalar-pilot.json
```

The artifact directory must be new. Missing tools, an oracle mismatch or a native failure fail the run; a poor token ratio is retained as a valid negative measurement. Core bodies are authored independently of emitted Surface Core. The source check initially caught an ordinary-System `with` spelling in the typed private call control; the corrected control uses the typed call form. This single-author development probe makes no first-attempt accuracy claim.
