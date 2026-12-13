# Move a vector with its metadata

Put a vector and its metadata in a record when they must move
together. In the [provider](../tests/modules/composition/owned.vive),
the stamp can be copied. The bundle owns the vector.

```vive
domain Meta = 0..=17
record Stamp value:Meta derive copy forget
opaque record Bundle data:vector.Vector<word> stamp:Stamp
pub type Parcel = Result<Bundle,word>
```

The [client](../tests/modules/composition/parcel.vive) selects `make`
and `finish`. It opens the returned parcel with `match move result`
and passes the bundle in the `Ok` case to `finish(move row)?`. It
cannot copy the parcel, import `Bundle` or open its opaque fields.
The client's own `Meta` is a different domain, used only for the
error code.

## Who owns the vector?

| Point in the program | Live owner |
| --- | --- |
| `make` checks `Meta(n)` after allocation | `data`. Its `using on fail` binding drops the vector if the conversion refuses. |
| `make` returns the parcel | The `Ok` payload holds the bundle, including the vector. |
| The client opens `Ok(row)` | The client holds `row` until it passes it to `finish`. |
| `finish` unpacks the record | `data`. The library registers it with `using` and drops it on exit. |

From the repository root, run

<!-- vive:run -->
```sh
./vive run surface/tests/modules/composition/parcel.vive --entry run --inputs 17
```

```json
{"status":"ok","result":34}
```

The provider adds the stored word to the stamp. Try 18 to exercise
the checked conversion. Try 0 to take the `Err` case, which contains
only the code 3 and allocates no vector.

## Compose larger products

A record can own another record or an alternative. The
[nested call example](owning-call-arguments.md) passes two boxed
owners through both kinds of aggregate. The [record tests](../tests/component/test_owned_records.py)
also show why a terminal expecting a different nominal record cannot
consume a bundle even when the fields match exactly.

[Permission rules](../spec/SPEC.md#vc-007) ·
[Sharing an owner across modules](owning-module-contracts.md) ·
[Earlier product studies](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/design/owned-wrappers.md)
