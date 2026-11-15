# Read a binary CID prefix

Use this component to read the first CID from a binary byte sequence. The caller retains responsibility for the surrounding storage-key format. `decode` follows the pinned Rust `Cid<64>::try_from(&[u8])` reader. On status 0 it returns the CID version, codec, multihash code, borrowed digest offset and length, and the length of the first complete CID. The caller can take the digest from its original input. Extra bytes remain available beyond `consumed`. For example, given `01 71 12 04 00 2f 80 ff a5`, the digest starts at 4, its length is 4, and the first CID consumes 8 bytes.

| Status | Pinned Rust outcome |
| --- | --- |
| 0 | Valid first CID |
| 1 | Top-level version or codec varint ran out of bytes. `Io(UnexpectedEof)`, “unexpected end of file” |
| 2 | Top-level nonminimal or unterminated ten-byte varint. `VarIntDecodeError` |
| 3 | Unrecognized version. `InvalidCidVersion` |
| 4 | Explicit version zero. `InvalidExplicitCidV0` |
| 5 | Invalid multihash code, size, or digest extent. `ParsingError` |
| 6 | The implicit CIDv0 digest ended before 32 bytes. `Io(UnexpectedEof)`, “failed to fill whole buffer” |

The C entry returns a record by value. Its `ok` field is true for all seven semantic statuses. Metadata is zero on a nonzero status. An inadmissible input region returns a record with `ok` false. The digest stays in the input slice until Rust constructs the multihash.

The reader decodes the first two numeric varints before testing for implicit CIDv0 or interpreting the version. It follows the pinned unsigned-varint decoder's 64-bit shift behavior even for a nonzero terminating tenth octet whose upper bits are discarded. The borrowed offset and consumed extent therefore refer to the bytes actually read, which can exceed the canonical header size.

```sh
core/.lake/build/bin/nativeC export-many --rust-bindings ports/defradb/cid_parse/decode.vive out \
    decode vive_cid_parse --value-root vive_cid_parse
```

The compiler writes the C unit, its declaration and the Rust binding to `out/vive_cid_parse.{c,h,rs}`. The storage adapter calls `vive_cid_parse::call` with its input slice. The [status names](cid_parse.h) include the generated C header.
