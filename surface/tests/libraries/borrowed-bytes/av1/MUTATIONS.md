# Byte boundary mutation gate

The original 4,381-row tape and 24 header / 12 window literals stay unchanged.
Six [frozen mutations](mutations.json) test the translation, independently of
Core admission: swapping fields, confusing refusal with success, passing a full
parent instead of its window, removing the inversion check, imposing payload
containment, and removing an ignored field's domain guard.

The last control uses [invalid-kind.vive](invalid-kind.vive), a separate
postimplementation holdout. Its Core success words are `(5,3,16)`. Source's
`Kind=0..15` must trap even when matching `_` for that field. Removing only that
guard would return `Result.Ok(5)`. This checks why C79's discarded scalar
spelling cannot automatically replace Source's checked ignored payloads. It is
not a changed AV1 expectation or a claim that the real endpoint returns kind 16.

Require actual admission and execution of correct and deliberately wrong Core.
Reference and native O0/O2/fatal sanitizers must agree on the exact wrong result
and distinguish it from the original literal. Repeat all six storage/call forms
and both guarded native memory placements. Keep normal loaders closed and the
actual packet adapter as the next separate gate.

Receiver `294fddc1` with Core tools `b9f2fff1` passes **72 Reference / 432 native
observations**. Twelve original programs and 36 altered programs all admit.
Correct and wrong results execute independently across all six storage/call forms,
three native modes and both read-only guarded-memory placements. Every deliberate
mistake yields its frozen wrong result; the independent intended result remains
unchanged. The [complete receipts](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/borrowed-byte-calls/admitted-mutations.json)
retain all 734 commands, 480 run rows, original/changed Core and Source APIs/maps.
The archive round-trips exactly and corruption checks reject missing admission,
changed APIs, removed sanitizers/guard placements and unsupported detection claims.
