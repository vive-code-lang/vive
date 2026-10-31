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
