# Match a record payload

[The provider](replies.vive) returns a stored `Result` or a variant with
several payloads. Use `?` on the invocation, then [match the returned
value](ok-match.vive). A stored `Err` is a case of that value. In a
[named alternative](named-match.vive), each field has its declared type.
`Left` and `Right` have the same fields and remain distinct types.
See [compound payloads](../../../spec/SPEC.md#s-outcome-008).

[Run both checks](../bindings/README.md) to compare 16 [original outcomes](CASES.json)
before and after export and through the C client. The [vector examples](actor/README.md)
also distinguish one evaluation of the producer from two.

The component tests exercise [loop exits](loop-exits.vive),
[discarded fields](discards.vive) and [generic inference](informed-inference/inferred.vive).
They also reopen two exports that match a value before [consuming a reader](../../pattern-in-scope/README.md).
In [one](informed-using/scalar-unrelated-record.vive) the caller imports
the concrete result alias without importing its generic constructor.

See the [original experiments](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/records/patterns)
for the earlier syntax, refusal recipes and measurements.
