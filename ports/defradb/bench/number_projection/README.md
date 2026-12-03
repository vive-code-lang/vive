# Check DefraDB’s JSON number conversion

DefraDB sorts numeric fields by converting each stored `serde_json::Number` to a binary64 value. This fixture checks the exact bits produced by three implementations of that conversion. Rust’s `Number::as_f64()` supplies the expected result. The runner gives the same stored variant and payload to the Core reference executor and a generated native C function. The test covers conversion at the boundary of `OrderBy`. [Pinned DefraDB caller](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/query/src/plan/orderby.rs) · [Rust oracle](oracle.rs) · [Core procedures](../../../../core/design/ieee/consumers/number.vive)

## Run the component check

Start in the Vive repository root with Python 3.11+, Cargo, Clang, `ar` and the [pinned Core toolchain](../../../../core/README.md#try-it). Cargo needs access to the packages in [Cargo.lock](Cargo.lock). The runner uses the selected Lean installation’s libraries and the compiled modules from the Core build.

```sh
(cd core && lake build nativeC)
lean_prefix=$(cd core && lean --print-prefix)
work=$(mktemp -d)
python3 ports/defradb/bench/number_projection/check.py \
  --lean "$lean_prefix/bin/lean" --work "$work"
```

A successful run prints a JSON summary with `cases` equal to `3376`. The `by_entry` counts identify the **stored variant** that Rust passed through `deserialize_any`. For example, a positive value made with the `i64` factory reaches `number_positive`.

| Core entry | Conversion | Expected cases |
| --- | --- | ---: |
| `number_positive` | Unsigned integer to binary64 | 1,710 |
| `number_negative` | Negative integer to binary64 | 626 |
| `number_float` | Preserve the stored binary64 bits | 1,040 |

If the comparison fails, inspect the corresponding rows in `$work/rust.tsv` and `$work/reference.tsv`. The Rust row contains the factory, raw value, selected entry, payload, expected bits and native bits. The matching reference row contains the Core result. `rounding.tsv` records three separate checks under upward rounding. Use a fresh work directory for a second compiler (`--cc gcc`) or a different built tree (`--core PATH`). [Runner](check.py) · [Inputs](fixtures.py) · [Rounding helper](rounding.c)

## Recorded runs

At Core `f48c20c`, the x86-64 Linux runs with Clang and GCC matched all 3,376 inputs, including rounding ties near 2⁵³, integer extrema, signed zero and subnormals. Under upward rounding both integer conversions refused and preserved the caller’s output. The float entry returned the negative-zero bits. [Corrected ordinary exports and reference execution](results-ordinary-f48.json)

Core `4a1b8c3` could trap on admission with an unmasked x87 exception already pending. The physical regression covers that initial condition. This Rust fixture starts with a clean floating-point environment and changes rounding. The earlier arm64 study and opt-in stored-query build used the scalar-region compiler with a different ABI. [Pending-exception regression](../../../../core/bench/ieee/check.py) · [Earlier ordinary exports](results-ordinary.json) · [Earlier arm64 result](results.json)
