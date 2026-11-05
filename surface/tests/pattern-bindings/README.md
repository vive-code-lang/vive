# Scalar pattern bindings

```vive
Ok(count) := read_count(input) else { return Err(0); }
return Ok(count);
```

The selected scalar names enter the enclosing block. The RHS and fallback see
its earlier scope; every fallback path must return or leave an enclosing loop.
The first trial excludes owning/VariantCall outcomes and composition with
failure-scope statements. Read [S-OUTCOME-007](../../spec/SPEC.md#s-outcome-007)
for the complete rule and [the small example](../../spec/examples/pattern-bindings.vive)
for a checked program.

[Exact evidence](../../../docs/research/results/surface-pattern-bindings/summary.json)
records 43 literal histories through candidate/control and inline/shared:
172 Reference and 344 native observations across eight C builds; all executables
are retired. All 28 Source
refusals and four admission controls agree. A separate focused replay closes the
original four-provider fixture-guard gap with eight checked snapshots. Final
compiler regressions pass 1,459 tests; receiver/evidence tests run separately.
These are finite checks, without a token-efficiency or native-refinement result.

The original [contract](CONTRACT.md), [literals](cases.json) and
[refusals](rejections.json) retain their preimplementation status and bytes.
Two omitted resource prerequisites initially produced S_LIBRARY; the
[explicit setup correction](setup-corrections.json) preserves their intended
custody outcomes and the original failures. Provider-produced invalid payloads,
observable call counts, full tool/edit controls and the
[same-accessor ablations](../host-ordering/algorithm/ablation/PLAN.md) remain open.

Replay after committing the receiver and building the exact Core tools:

```sh
.venv/bin/python surface/tests/pattern-bindings/replay.py \
  --artifacts .local/object-model-research/pattern-bindings/NEW_RUN \
  --lake /absolute/path/to/core-pinned/lake \
  --core-built-from FULL_ACTUAL_CORE_BUILD_COMMIT \
  --freeze a320a980c74ef7dec5b3786f52967e47b9b23d36
```

Use a fresh output directory. The report preserves raw actors and isolated Core,
map and C artifacts; it retires inactive owned binaries before declaring a pass.
The focused provider receiver lives in
[`cross_layer/pattern_providers.py`](../cross_layer/pattern_providers.py).
