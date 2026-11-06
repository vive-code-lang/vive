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

The output must be fresh. Use tiktoken0.12.0 and cached cl100k_base/o200k_base;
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
