# Update a field after a fallible read

In [the typed example](updates.vive), `keep` updates one scalar and `replace` updates a whole pair. Both save a copy of the original record, open a vector and pop one value. `using` releases the vector on either exit. The `on fail` handler turns a refused read into a stored `Err(0)`. Refused vector growth returns the same stored error before the optional range check. A failed narrowing inside `prepare` refuses the call before that handler is installed.

```sh
./vive run surface/tests/records/field-scopes/updates.vive --entry keep --inputs 7 false 0
./dev check surface --test component.test_record_field_scopes
```

The first call returns `Ok(7)`. The test replays [six recorded histories](CASES.json) in Reference and through both native scalar exports. Nesting the read inside a conversion preserves the result. Popping twice empties the vector and returns `Err(0)` instead. Neither change affects the public signature.

The [draft source](source.vive), [contract](CONTRACT.md) and [qualification](QUALIFIED.json) describe the earlier compiler. Its [replay instructions](https://github.com/vive-code-lang/vive/blob/909abda2/surface/tests/records/field-scopes/README.md) include the original nested-expression refusal.
