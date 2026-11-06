# Frozen authored-source screen

`source_count.py` counts all twelve complete Surface/handwritten-Core editions
against independent frozen Source883/Corec353 byte records and restored runtime
inputs. It never counts generated Core as handwritten source, invokes language
tools or makes model requests. Root reviewed the private source-only draft and
its addressed objects before promotion.

```sh
.venv/bin/python -B surface/tests/context/focused-edits/source_count.py \
  --source-revision FULL_CLEAN_PRODUCER_HEAD \
  --runtime-root docs/research/results/surface-custody-context/focused-edited-runtime/raw/normal/run \
  --output .local/object-model-research/focused-edit-source-counts-01
```

The output must be fresh. Use tiktoken 0.12.0 and cached cl100k_base/o200k_base;
a cache miss refuses network access. Complete program-only and program-plus-one-LF-
plus-provider frames are tokenized directly. Provider-only counts are disclosed
separately; component counts are not additive. Retain all twelve pair rows,
including Core's E02 no-op and shared baseline bytes, full-unit deltas, ratios and
C−2S. A positive margin alone does not establish the minimum task-cost gate.

This is an informed raw-source diagnostic. Static nominal/refinement/exact-owner
guarantees differ; the counts do not qualify matched-guarantee acceptance. Shared
observer/SDK/transport/qualification engineering is separately identified, not
scored as model input here. Actual agent-facing teaching, schemas, context, tools,
retrieval, failures, repairs and verification belong in the
[maintenance trial](../../../authoring/resources/focused-maintenance.md).
No whole-agent, held-out, runtime or deployment result follows.

## Observed result

The first run at `184f45535` passes all byte-identity/accounting checks. All 48
source rows miss the 0.50 threshold. Across both editions/encodings, program-only ratios range
0.722–0.818 and provider-inclusive ratios0.821–0.885. These are source counts,
not provider usage. The following after-edition counts retain every task; each
cell gives Surface/Core.

| Task | Program cl100k | Program o200k | With provider cl100k | With provider o200k |
| --- | ---: | ---: | ---: | ---: |
| E01 | 343/446 | 344/446 | 598/701 | 599/701 |
| E02 | 334/434 | 335/434 | 589/689 | 590/689 |
| E03 | 332/460 | 333/460 | 587/715 | 588/715 |
| E04 | 359/478 | 360/478 | 614/733 | 615/733 |
| E05 | 375/484 | 376/484 | 630/739 | 631/739 |
| E06 | 333/435 | 334/435 | 588/690 | 589/690 |

Every C−2S margin is negative. Repeating these unchanged clients with identical
shared setup cannot reach the source floor; focus/context savings cannot repair
this separate source result. Keep the upcoming E05 trial as a bounded context/
repair instrumentation diagnostic. Broader language work must remove more real
algorithm/lifecycle work, with equally factored Core and preserved guarantees.

[Complete result](../../../../docs/research/results/surface-custody-context/focused-edit-source-counts-summary.json)
records immutable inputs, every before/after row and release restoration.
