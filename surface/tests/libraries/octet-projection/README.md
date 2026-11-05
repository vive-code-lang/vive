# Octet metadata is not a Surface word binding

This provider freezes the query expectation before the reported Core projection
repair: both declaration engines must preserve `value` as `{kind: u8}` and
`input` as `{kind: slice, element: {kind: u8}}`. It must not widen either to
word. Existing Surface declaration selection retains those complete types;
the ordinary scalar word binder rejects both. No Surface octet syntax, ABI
transport or collection connector is admitted by retrieving the interface.

Run `./surface/vive core-api FILE --lake PATH` with this provider after Core's
fresh query dependencies build. The matched compiled engine uses
`--core-query compiled`. A stale olean is never a substitute for a successful
refresh. The actual interpreted/compiled query comparison now passes at
`f6d33b76`, after Mogball's projection repair; both Surface word bindings reject.
The retained receipt is
[`octet-projection.json`](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/provider-bound-edits/rechecks/octet-projection.json).
