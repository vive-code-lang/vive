# Read a binary CID prefix

[`decode`](decode.vive) finds the first CID in a byte slice using the pinned Rust `Cid<64>::try_from(&[u8])` rules. A storage key can contain more data after that frame. The result gives the version, codec, hash code, digest offset, digest length and number of bytes consumed.

```text
01 71 12 04  00 2f 80 ff  a5
header       digest        suffix
offset 0     offset 4      offset 8
```

Here the digest is `input[4..8]` and `consumed` is 8. Rust borrows the digest from the input until it constructs the multihash. The key reader can then resume at `input[8..]`. Use the [frame writer](../cid_frame/README.md) to serialize a typed CID in canonical form.

## Generate the C and Rust bindings

Run from the Vive repository root. The export writes `vive_cid_parse.c`, `vive_cid_parse.h` and `vive_cid_parse.rs` into the temporary directory.

```sh
(cd core && lake build nativeC)
out=$(mktemp -d)
core/.lake/build/bin/nativeC export-many --rust-bindings \
  ports/defradb/cid_parse/decode.vive "$out" decode vive_cid_parse --value-root vive_cid_parse
```

`--cid-parse-core core` installs the [storage adapter](binding.rs) for blockstore and merge-marker keys in the [Rust port](../integration.md#build-the-port). It passes the slice to `vive_cid_parse::call`.

## Interpret the result

The C entry returns a record by value. Read `ok` first. A false value means the input region failed admission. A true value means the parser produced one of the following [statuses](cid_parse.h). Only status `0` has usable metadata. The other statuses zero the metadata fields.

| Status | Cause | Rust result |
| --- | --- | --- |
| 0 | Complete first CID | Parsed CID |
| 1 | Input ends inside the version or codec varint | `Io(UnexpectedEof)`, “unexpected end of file” |
| 2 | Nonminimal top-level varint or ten bytes without a terminator | `VarIntDecodeError` |
| 3 | Unrecognized version | `InvalidCidVersion` |
| 4 | Explicit version zero | `InvalidExplicitCidV0` |
| 5 | Invalid multihash code, size or digest extent | `ParsingError` |
| 6 | Implicit CIDv0 with fewer than 32 digest bytes | `Io(UnexpectedEof)`, “failed to fill whole buffer” |

The reader decodes the first two varints before testing for implicit CIDv0. A nonzero terminating tenth octet follows the pinned decoder’s 64-bit shift behavior, which discards its high bits. Use the returned offsets to advance through the original bytes. Re-encoding the decoded integers can shorten the header.
