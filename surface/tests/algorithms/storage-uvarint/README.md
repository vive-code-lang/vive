# DefraDB ascending key reader

The [codec](../../stdlib/be/keys.vive) reads the unsigned prefix of a
DefraDB storage key. It accepts the short encodings and uses the
[big-endian reader](../../stdlib/be/README.md) for longer fields.
An incomplete integer returns `Missing`. A complete integer returns
`Found(width, value)`. The width includes the marker and ranges from
1 to 9 bytes. A complete prefix can be followed by other keys.

<!-- vive:run -->
```sh
./vive run surface/tests/stdlib/be/keys.vive --entry read --inputs hex:f908f0ff
```

```json
{"status":"ok","result":{"tag":"Found","payload":[3,2288]}}
```

The [Rust-facing client](source.vive) reports presence, width and
value through three scalar slots. The caller uses the width to
borrow the suffix of the original input. An invalid window refuses
before publishing a result. See the [writer](writer/README.md) and
[document-index keys](document-index/README.md).

## Check the wire values

```sh
python3 surface/tests/algorithms/storage-uvarint/check.py /tmp/vive-storage-keys
```

The [runner](check.py) exercises the source and a relocated bundle
through Reference and native C at `-O0` and `-O3`. The
[reader inputs](cases.json) and [writer inputs](writer/cases.json)
supply 90 cases. The native observer checks the entire buffer and
untouched output slots. Choose a fresh output directory.

## Run the pinned Rust crate

The [host replay](host.py) extracts Rust revision
`76e33a06a85d4e5108a59f2aac92070df70e51de` and the
[port adapters](https://github.com/vive-code-lang/vive/tree/55943b26ed1de6a2b16035995934688ecf4091a6/ports/defradb)
into a temporary directory. Both Git revisions must be available.
The replay leaves the upstream checkout untouched. Use Rust 1.98
or later and the dependencies in the upstream lock file.

```sh
python3 surface/tests/algorithms/storage-uvarint/host.py /path/to/defradb.rs vive --document-index
```

The `vive` route calls this codec. Use `stock` for the original Rust
or `core` for the preserved physical workers. The replay adds `pub`
to each selected physical host entry and leaves its body unchanged.
With no flag it substitutes the reader only. `--writer` also selects
canonical writes. `--document-index` includes the writer and both
public key constructors. Cargo runs the same locked crate tests for
each route.

## Earlier qualification

See the [original client and commands](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/algorithms/storage-uvarint/README.md)
for the revision and configuration of these receipts.

The [source, compiler outputs and raw receipts](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/storage-uvarint-darwin-20261113.tar.gz)
include a saved reader. The archived inputs follow the repository’s
[DefraDB provenance and notice record](../../../../docs/licensing.md).

```sh
python3 scripts/artifacts.py restore storage-uvarint-darwin --from release
packet=.research-cache/evidence/pattern-in-scope/storage-uvarint-darwin-20261113
python3 -O "$packet/review_saved.py" "$packet"
```

The [canonical writer](writer/README.md) uses the same Rust receiver with
`--writer` to exercise both ends of the storage format.
The [document-index receiver](document-index/README.md) uses `--document-index`
to exercise composed byte modules in the actual primary and alias key constructors.
