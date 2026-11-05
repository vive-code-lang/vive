# Word-span connector preparation

This guide tracks [#303](https://github.com/vive-code-lang/vive/issues/303).
The explicit `view input:Words` trial is implemented locally at `07f7fd7ed`:
one synchronous read-only whole-root Core span, with raw unsigned-64 elements
and element counts. Source scalar domains remain bounded by `2^32-1`.
Production syntax and broader view composition remain open.

The initial candidate passes 72 Source/provider jobs, 82 emitted Core admissions
and 23 unchanged raw refusal codes. All 1,152 then-current Python tests pass.
These admission/component results do not complete runtime qualification.
Jeff's shared-borrow lowering is now integrated; fresh combined tools and the
runtime, physical host, editor/freshness and mutation gates remain pending.
Two failed runtime attempts retain their reports: provider mask admission
before execution, then imported Fault-name projection after 64 Reference/384
native observations. The explicit repairs preserve all independent value and
trace expectations.
The [contract](CONTRACT.md) and literal [behavior tape](behavior.json) were frozen
at `2d46327e5`. The [host-boundary tape](host-boundary.json) is prospective,
unexecuted input to later physical tests. No Source or native execution is
reported here.

| Actual gate | Observations | Source |
| --- | ---: | --- |
| Existing checked Core procedures and authored provider | 43 direct Reference observations | `ef98abfe5` |
| Explicit error-field observer | Five Reference observations | `ef98abfe5` |
| Existing byte binder refuses a word-span carrier | Three refusals | `ef98abfe5` |
| Provider and error adapter | Two actual Core admissions | `ef98abfe5` |

Core tools were refreshed at `2d46327e5` using Lean 4.19.0. The observer in
[SpanReference.lean](SpanReference.lean) consumes actual inputs, without reading
expected results. It reports real host outcomes, raw Fault text, allocation and
custody counters, and byte regions. All 48 cases have zero allocation/owner
effects and no byte regions. This is neither native evidence nor a general
no-copy proof.

Independent review found an observation-boundary mistake in five original
rows: internal error fields were listed as public host outputs. Core's host
observer publishes no words on ordinary refusal. The original tape remains
unchanged. The [explicit projection](observation-corrections.json), frozen at
`40fcc7069`, records that distinction; a separate
[checked adapter](error-observer.vive) publishes tag zero plus the actual internal
error word on success. Prospective Source guards/outcomes remain untested.

The [receipt index](../../../../docs/research/results/readonly-word-spans/summary.json)
and [raw compressed JSON](../../../../docs/research/results/readonly-word-spans/core.json.gz)
retain the exact Git/tool/freeze revisions, metadata and five command transcripts.
The [receipt validator](evidence.py) rejects changed observations, missing
admissions and promotion into Source/native claims. Six regression groups pass
ordinary and optimized Python; validating a receipt does not authenticate an
external execution.

Reproduce only with clean guarded sources and a new ignored output directory:

```sh
.venv/bin/python surface/tests/libraries/word-spans/check_core.py \
  --lake /path/to/core/lake --core-tools-built-from BUILD_REVISION \
  --projection-freeze 40fcc7069 --artifacts .local/word-span-core
```

The [Source freeze](SOURCE.md) now contains 63 cases and separate target-refusal
contracts. Next qualify their actual current refusals before parser/checker
changes. Then qualify
both normal tools/editors and actual Core/native behavior, including precise
host duties, guards, effect order and admitted translation mistakes. Existing
Bytes, scalar and nominal identities must stay intact. No speed, binary-size,
minimum 2x token or general resource/loan result follows from this gate.
