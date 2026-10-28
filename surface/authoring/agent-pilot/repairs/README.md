# Repair cost is a separate result

Both languages repaired all six public defects on their first model submission,
but **Surface consumed more provider tokens in total**. This result does not
meet either minimum 2x gate, despite shorter final Surface source.

The seeds froze at `5eb6436a`; execution ran at `136227bb` with coherent Core
tools `c11bc1a9`. All twelve seeds first failed in the intended stage: ten passed
admission and disagreed with the independent Reference oracle; the two missing
terminators failed language loading/checking. No model request ran before that
complete qualification. The model received the broken source and actual bounded
feedback, not the defect table or a fixed solution.

| Task | Surface final source | Core final source | Surface model tokens | Core model tokens |
| --- | ---: | ---: | ---: | ---: |
| Loop ordering | 71 | 75 | 2,807 | 2,777 |
| Input bound | 32 | 49 | 2,015 | 3,245 |
| Missing terminator | 53 | 42 | 8,348 | 3,182 |
| Boolean operation | 25 | 49 | 1,968 | 2,749 |
| Tariff rate | 66 | 71 | 2,350 | 2,929 |
| Helper increment | 43 | 74 | 3,086 | 4,570 |
| **Total** | **290** | **360** | **20,574** | **19,452** |

Source counts agree under both pinned tokenizers. Provider totals include input,
cache creation/reads and output including thinking once. The entire initial
source, teaching and feedback are included in each request; the supplied broken
seed is not counted as a failed model attempt. No human repaired model output.
Every accepted program passed 227 Reference and 908 native observations per
language, across Clang O0/O2, GCC O2 and Clang ASan/UBSan, including trap sentinels.
All sanitizer execution logs were empty.

The model ratio of totals is **1.058**: Surface used about **5.8% more**. With six
accepted tasks each, tokens per accepted repair are **3,429 versus 3,242**.
The median paired model ratio, **0.759**, does not erase the total-cost loss.
The missing-terminator response dominates Surface's total; a single stochastic
sample cannot establish why or prove a persistent language weakness. It does
show why source length and a successful-only median are insufficient by
themselves. The median final-source ratio is **0.791**.

[Full retained evidence](../../../../docs/spec/results/surface-agent-repairs.json)
includes all seed failures, model-visible feedback, responses, usage and actual
output observations. This public max-effort Opus 5.5 cohort measures a controlled
repair loop, not unrestricted agent work, hidden tests or production reliability.
Keep it separate from [new generation](../README.md); do not pool the two into
a headline or discard the costly syntax repair. The later unused-operator
primer correction is disclosed in the [generation protocol](../PROTOCOL.md).

Run the same qualified harness with `--repairs` and a fresh artifact directory.
The [repair protocol](PROTOCOL.md) fixes defects, budgets and accounting. The
broader work remains resource/module maintenance, repeated models and compact
contracts that preserve nominal meaning. Neither this negative result nor the
earlier 2.15x repeated-use source example is a stopping point.
