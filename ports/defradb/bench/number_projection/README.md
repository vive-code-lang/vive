# JSON number projection for DefraDB

DefraDB’s numeric `OrderBy` converts each `serde_json::Number` to binary64. The pinned Rust implementation uses `Number::as_f64()`. This fixture runs that exact method and compares its result with three checked Vive procedures. Rust supplies the actual stored variant and payload via `deserialize_any`. Vive converts unsigned and signed integers and preserves the bits of a stored float. [DefraDB caller](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/plan/orderby.rs) · [Vive source](../../../../core/design/ieee/consumers/number.vive)

All 3,376 cases agreed bit-for-bit between pinned `serde_json` 1.0.149, the experimental typed evaluator and generated arm64 code called from Rust. The corpus includes both integer rounding ties around 2⁵³, signed and unsigned extrema, negative zero and subnormals. It constructs real `Number` values with the three Rust factories, so a positive `i64` reaches the same unsigned variant as a `u64`. Separate processes exercised incompatible rounding and checked that refusal preserved the caller’s output. [Measured results](results.json) · [Scalar compiler and its scope](../../../../core/design/ieee/README.md)

The stored `OrderBy` node still calls Rust for this conversion. This fixture exercises one potential replacement. Field lookup, sorting, document ownership and public-query execution have separate acceptance tests.

Run from the repository root with a built Core and Lean 4.19. The working directory receives generated C, the native object, the real Rust/FFI rows and the typed reference outputs.

```sh
python3 ports/defradb/bench/number_projection/check.py \
  --lean "$LEAN/bin/lean" --work "$WORK/number-projection"
```
