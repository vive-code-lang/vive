# Pattern helpers and resource scopes

Scalar pattern bindings can live in helper functions called by resource-scope
functions. The helper keeps ordinary typing and custody checks; its selected
payload remains visible in the enclosing block.

```vive
read_value(edit h:Reader) -> Result[Total,Code] {
  Ok(value) := read_reader(h) else { return Err(0); }
  return Ok(Total(value));
}

pub run() -> Result[Total,Code] {
  using keep h := open_reader();
  value := read_value(h)?;
  done := close_reader(h)?;
  return Ok(value);
}
```

This excerpt uses the declarations in the complete
[Reader fixture](sources/reader/keep.vive). Mixing a pattern and `using` in the
same function still rejects, even in unused functions or nested syntax.
Owning and VariantCall patterns remain excluded. The existing explicit
WordGroup opt-in is required for the separate multi-output fixtures.

The [twenty-case contract](CONTRACT.md) and [literal expectations](cases.json)
were frozen at `bae5e3e6d` before implementation. They cover keep/replace cleanup,
error zero, malformed produced and cleanup payloads, imported constructors,
retained owners, unused helpers and both cumulative expansion limits. C01
explicitly migrates the old unrelated-function example; the original rejection
packet and receipts retain their bytes and historical meaning.

Implementation `66c291690` passes 48 affected tests in normal and optimized
Python, and all 1,861 Python regressions. Paired draft.97/contract108 describes
the admission change. Four actual provider checks and complete declaration
snapshots pass; eight actual-interface Source checks per Python mode include a
genuine VariantCall refusal and the unchanged WordGroup opt-in boundary. Those
receipts are retained in the [preparation summary](../../../docs/research/results/surface-pattern-scope/preparation-summary.json).

The normal primary replay at `7c1d1be3e` passes all 809 actors, 102 Reference and
204 native observations. All 52 outputs are retired. Independent saved reading
and nine corruption groups per reader mode pass; all 2287 runtime members
standard-restore byte/mode exactly. The [runtime summary](results/summary.json)
keeps original execution and later saved inspection separate. Its first preflight-only receiver
failure remains separate. [Normal tool edits](normal-tools/CONTRACT.md) and
[unmasked module values](module-values/CONTRACT.md) have their own frozen packets.

Source admission, actual provider binding, Reference/native behavior, normal
tool/edit behavior and complete task cost are separate gates. Optimized Source
product preservation and normal tool/edit gates remain pending. No new Core operation or ABI, native
theorem, performance result or minimum token-efficiency result follows.
