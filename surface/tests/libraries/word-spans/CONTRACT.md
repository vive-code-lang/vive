# Read-only word-span behavior before Source syntax

Prospective contract for [#303](https://github.com/vive-code-lang/vive/issues/303),
following the [entry study](../../../../docs/research/readonly-word-spans.md).
No new Surface type, spelling, admission or runtime path is selected here.
Freeze this behavior before implementing the connector, then separately freeze
actual Source programs and current refusals before changing the frontend.

The initial proposal offers one synchronous read-only whole-root Core span,
containing arbitrary unsigned 64-bit carrier words. Its count is in **elements**,
not bytes. A nonzero host subarray origin remains observable. There is no
narrower element-domain promise, mutable/stored/returned view, Source subspan,
resource mixture or generic admission. Existing scalar domains retain their
current upper limit, `2**32-1`; raw high-bit elements do not widen that limit.

`behavior.json` gives literal input backing, half-open host subarray positions,
Core arguments/results and **prospective** Source observations. These are
distinct evidence layers. Running the Core expectations alone cannot qualify
the Source expectations or its output guards. Returned-domain and entry-domain
traps, ordinary provider errors and Core Fault stay distinct. Ignoring a result
cannot skip its guard. A nullary error has no invented payload; `report_error`
separately tests error zero and out-of-domain active error fields.

For `[7,256]`, selecting the first element with a returned domain `0..255`
may return seven. Selecting the second traps **after** the provider returns.
A provider may inspect the second raw word and return seven. None of these
calls certifies every input element as a Byte. A future semantic domain span
requires a separate validation/certification and effect-order contract.

The ordinary Core controls come from its existing `read_at`, `count_words` and
`retry_cap`. The separately authored [provider](provider.vive) adds raw-element
inspection, a source-located Fault and active ordinary-error payloads. A source
model is not used to generate the expected values. Core/reference tests must
observe exact selected outputs, unchanged input and zero owner/allocation
effects. Native tests later need live guarded storage, publication sentinels,
precise host admission and admitted wrong-translation controls.

Host obligations and checked refusals are separate in `host-boundary.json`.
Alignment/writability of result slots and actual backing liveness are caller
duties; do not execute undefined misaligned/read-only output calls as expected
runtime refusals. Impossible count/range cases must reject before access.
Finite pointer/allocation observations are not a universal no-copy proof.

Keep old Bytes, scalar and nominal controls unchanged. Review the paired specs
before any actual Source admission. Preserve the original tapes and record
later informed additions/corrections separately. No speed, size, default-integer,
token-efficiency or general borrowing claim follows from this contract.
