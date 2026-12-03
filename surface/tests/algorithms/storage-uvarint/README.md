# DefraDB ascending key reader

The [Surface reader](source.vive) decodes the unsigned prefix of a borrowed
DefraDB storage key. It represents an incomplete integer as `Missing` and a
complete one as `Found(width, value)`. The checked window wrapper can trap before
decoding begins. On the Rust side, the compiler-generated binding borrows
`&[u8]`. The pinned storage code constructs its signed value, original suffix,
document short ID or exact public error. The existing port continues to use its
[Core reader](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/uvarint/read.vive).

The [contract](CONTRACT.md) and 27 literal histories were frozen at `1b9274777`.
Both ordinary Surface call modes passed 54 Reference and 108 Apple Clang O0/O3
observations, including the full `u64::MAX`, noncanonical long zero, ordinary
incomplete input, and two deliberately invalid windows. Each native call checked
three output sentinels and the complete immutable backing. Reference recorded
zero allocations.

The [Cargo receiver](host.py) builds the actual locked storage crate at
`76e33a06a85d4e5108a59f2aac92070df70e51de`. It replaces only the crate-private
reader, preserving all other Rust call sites and the stock encoder. From the
Vive root, fetch the pinned DefraDB port sources for the receiver. Replace
`/path/to/defradb.rs` with an upstream checkout containing the Rust revision
above and use its required toolchain.

```sh
./benchmarks/bench inputs defradb
python3 surface/tests/algorithms/storage-uvarint/host.py /path/to/defradb.rs inline
```

The other selections are `stock`, `core` and `shared`. Each passed eleven
upstream key-utility tests, nine document-index tests, three existing Vive port
integration tests and one [borrowed suffix test](consumer.rs) on Darwin arm64
with Rust 1.99.1. The existing integration suite sweeps all single markers,
all 2,048 compact encodings, all long widths, truncations and signed-order
boundaries. The added consumer checks pointer identity in an interior window,
the one-past-end empty suffix and the document layer’s rejection of a complete
integer zero. A first scratch host build hid the crate-private reader from its
document-index sibling. The receiver preserves its original visibility.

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
