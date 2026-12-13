# Pass one byte and a slice of bytes

The [client](bytes.vive) passes a scalar and borrows two array elements.
The [provider](provider.vive) takes `u8` and `slice<u8>` respectively.
Replacing the scalar or the array elements with words fails at the
checked call. Run these commands from the repository root.

```sh
./vive run surface/tests/libraries/octet-projection/bytes.vive --entry check --inputs '[9,[3,4]]'
python3 -m unittest surface.tests.component.test_octet_projection
```

The call returns 11. See [checked Core calls](../README.md) for a caller
that converts a returned word.

## Earlier declaration query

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
