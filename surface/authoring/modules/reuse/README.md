# Complete-source module reuse controls

The [protocol](PROTOCOL.md) and 96 [literal outcomes](cases.json) were frozen at
`e51f8c6f` before the four source arms. Flat clients may specialize their constant
increment; modular clients share one ordinary checked helper. The eight-step
flat client returns ordinary error zero for every admitted input. Invalid input
still traps and leaves the caller's output words unchanged.

## Qualification and provenance

All 32 authored clients pass source admission. The initial handwritten Core
helper reversed the move operands; `6825a241` corrected them to `move total value`.
The failed draft stays in history and is not first-attempt agent-success evidence.

The [post-repair execution report](../../../../docs/spec/results/surface-module-reuse-lexical.json)
uses source `faaeaf2e` and Core tools from `9a2dd5ea`. Clang and GCC each pass
576 Reference /1,728 native observations across the four arms, both Surface call
strategies and O0/O2/ASan+UBSan. An admitted wrong-helper mutation is detected.
All 576 sanitizer execution stderr files per compiler are empty. The earlier
[pre-repair run](../../../../docs/spec/results/surface-module-reuse.json) remains
separate; neither record is a general native-correctness proof.

## Complete-source counts

The [count report](../../../../docs/spec/results/surface-module-reuse-counts.json)
records counting code and inputs at `ba8b6e38`, separately from the execution pin.
All counted source files match their qualified Git blobs. Both tiktoken 0.12.0
encodings, cl100k_base and o200k_base, give the following source counts:

| Clients | Flat Surface | Modular Surface | Flat Core | Modular Core | Best Surface / best Core |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 54 | 116 | 81 | 160 | 0.667 |
| 2 | 108 | 149 | 162 | 206 | 0.667 |
| 8 | 417 | 347 | 620 | 482 | 0.720 |

Each unique shipped source file is counted once, including shared declarations,
imports and helper bodies. The report also retains per-client cold totals and
repeated uncached totals. Flat source wins for one or two clients; shared helpers
win at eight on both sides. Surface saves about 28–33% against the strongest
qualified Core arm here. **The minimum 0.50 ratio is not met.** Reuse alone does
not establish a 2x gain, and Core receives the same reuse opportunity.

## Retrieval costs

For eight independent requests, these are the exact compact request-plus-response
totals. No model cache is assumed. The report retains the one/two-client counts
and every actual exchange as well.

| Workflow | cl100k tokens | o200k tokens | Behavior available |
| --- | ---: | ---: | --- |
| Complete source and revision | 1,518 | 1,519 | All loaded source |
| Selected API | 921 | 921 | Contracts only |
| Selected body | 2,198 | 2,215 | Helper body omitted |
| Selected, then expanded helper | 4,740 | 4,766 | Both bodies, two exchanges |
| Reachable bodies in one request | 2,542 | 2,551 | Both bodies, one exchange |

The single-request structured view costs 1.675/1.679 times the complete-source
control; two exchanges cost 3.123/3.138 times. Metadata outweighs filtering for
these tiny modules. A shorter API-only response cannot substitute for helper
behavior. Private dependency edits change the source revision without changing
the API; public domain edits change both. Those freshness probes do not qualify
the changed contract for execution.

Next evaluate an explicit checked-source reply and an optional size-based choice
between complete source and structured context. Keep the existing structured
format available, include revision/validation/trust-boundary metadata in both,
and reject invalid selections before choosing a format. Test small modules and
large files with unrelated bodies. Byte selection must not be advertised as a
token guarantee; count both tokenizers and retain losses. This is a tooling
experiment, not new language syntax or a reason to weaken public contracts.

Prompts, teaching, tool schemas/provider framing, reasoning, repairs, cache
behavior, runtime performance and held-out agent success remain unmeasured. The
common C observer is excluded equally from source counts. Neither the source
minimum nor the whole-agent gate is established.

To recount the historical inputs, use a clean checkout of
[`ba8b6e38`](https://github.com/vive-code-lang/vive/tree/ba8b6e387f3850ab4ec39ea19f95ce3fc6a9cf18) with its
Git history. The Core module in this checkout has changed since the execution study.
Run from that checkout's root with `surface/authoring/requirements.txt`
installed in `.venv`.

```sh
.venv/bin/python surface/authoring/modules/reuse/count.py \
  --output /tmp/vive-module-reuse-counts.json
```
