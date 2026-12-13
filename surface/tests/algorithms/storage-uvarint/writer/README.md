# Writing canonical ascending storage keys

The [writer](source.vive) selects the [shared codec](../../../stdlib/be/keys.vive).
`width(value)` counts the complete encoding. Values below 240 fit in
one byte. Values through 2287 fit in two. Larger values use a marker
and a minimal big-endian payload. The longest key occupies nine bytes.

`write(edit output, value)` checks the width before writing. A short
destination leaves the bytes unchanged and refuses. A successful call
returns the width and leaves the rest of the view available.

<!-- vive:run -->
```sh
./vive run surface/tests/algorithms/storage-uvarint/writer/source.vive --entry write --inputs hex:ffffffff 2288
```

```json
{"status":"ok","result":3,"mutableBytes":[[249,8,240,255]]}
```

The [Rust adapter](append.rs) resizes a vector by the selected width,
then lends its initialized suffix to the writer. The [frozen
cases](cases.json) include 19 canonical values with exact, spare
and short destinations, plus six checked windows.

See the [wire and Rust replays](../README.md#check-the-wire-values).
The [crate tests](consumer.rs) also append and read a sequence of keys
in one vector and canonicalize a redundant encoding.

## Earlier qualification

See the [original client and commands](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/algorithms/storage-uvarint/writer/README.md)
for the revision and configuration of these receipts.

[Raw commands, exact outputs and saved reader](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/storage-key-writer-20261113.tar.gz)
include the frozen inputs, both checked Source products and actual Cargo output.

```sh
python3 scripts/artifacts.py restore storage-key-writer --from release
packet=.research-cache/evidence/pattern-in-scope/storage-key-writer-20261113
python3 -O "$packet/review_saved.py" "$packet"
```

[Public Rust codec runtime](../../../../../benchmarks/results/2026-11-13-surface-storage-keys/README.md)
compares the direct host adapter with stock Rust, Core, std.be and a one-call
scratch-buffer control on resident and growing Vecs.
