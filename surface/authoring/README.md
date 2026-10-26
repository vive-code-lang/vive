# Scalar authoring development probe

This six-task probe compares complete Surface modules with independently handwritten, idiomatic Core source implementing the same scalar behavior. Tasks are fixed in `tasks.json` before token counting. It is an engineering probe by one implementer, not a blind authoring study, a held-out corpus or a whole-agent cost result.

Each source must pass independent mathematical/literal expectations through actual Core reference and native C execution. Both sides use the callable word interface. Every failure must preserve the result pointer; Bool false is a successful result containing zero. Task-specific declarations, checks and helpers count toward source cost. Generated Core is retained for debugging and never used as the direct-Core authoring baseline.

Count the full UTF-8 source, including module/import declarations and formatting, with pinned `tiktoken` using both `o200k_base` and `cl100k_base`. Report each task, medians of paired ratios, total source counts and every rejected or failed case. Do not select only favorable tasks. No source ratio passes S3 by itself; prompts, schemas, diagnostics, repairs and unsuccessful attempts remain necessary for the later agent study.

Use the same algorithm on both sides. The direct-Core control may exploit proved bounds, existing conditional instructions and private procedures; it must not retain avoidable guards or temporaries merely to make Surface look shorter. Any control repair remains in Git history. The programs are scalar kernels; resource, concurrency, host-view and application findings require different tasks.

The initial task set covers a reduction loop, checked subtraction, a boundary clamp, Boolean implication, a piecewise tariff and repeated checked helper calls. Whole-module and optional repeated-use costs must be reported separately. No external helper, generated wrapper or type-prelude cost may disappear from one side's accounting.

The protocol and candidate sources are development material. Published tasks and expectations must not later be presented as unseen evaluation cases. See [the complete measurement protocol](../TOKENS.md) and [independent testing requirements](../TESTING.md).
