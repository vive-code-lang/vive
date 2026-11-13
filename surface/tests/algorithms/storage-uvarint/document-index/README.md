# DefraDB document-index keys from composed byte modules

The [Surface client](source.vive) builds the primary document key and alias
prefix in a caller-supplied buffer. It imports both the [ascending key
codec](../../../stdlib/be/keys.vive) and [std.be](../../../../std/be.vive).
The codec also imports std.be. Both imports must resolve to the same module and
word type. These are the real constructors in the
[pinned storage crate](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/keys/doc_id_index.rs).

A zero ID omits the numeric segment. A nonzero ID uses the ascending encoding
after a slash. An alias prefix ends in another slash. Nine [literal
keys](keys.json) cover the two compact marker boundaries, a long word with
distinct bytes and the maximum 64-bit ID. Each supplies three calls with exact,
extra and one-byte-short space. The short call returns ordinary `Err(0)`
before writing. A 28th call passes mode 2, which traps before writing or
publishing any result.

Run the standalone byte histories and the public Rust constructors separately:

```sh
python3 surface/tests/algorithms/storage-uvarint/document-index/check.py
python3 surface/tests/algorithms/storage-uvarint/host.py /path/to/defradb.rs inline --document-index
```

The byte replay invokes the ordinary Surface frontend, Core Reference and
native O0/O3 in both call modes. The host command selects `stock`, `core`,
`inline` or `shared`. It uses the existing port patch for the two public
constructors and keeps the upstream alias suffix builder and key consumers.
It also calls the selected route's individual ascending encoder and decoder.

At `432303ab9`, the ordinary frontend rejects the three-module client with
`S_VIEW` during checking. The two-module codec remains usable. The stock and
handwritten Core host routes each passed 26 Rust tests on Darwin arm64.
Production Source replay and substitution depend on the Surface compiler's
module-composition change.
