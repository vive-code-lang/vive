# Write a binary CID frame

Use this writer when Rust already has a typed CID and needs its canonical binary frame. For untrusted serialized input, use the separate [CID parser](../cid_parse/README.md). `encode(version, codec, hash, digest, output)` writes the canonical binary form of a typed Rust `Cid<64>` into a caller-provided byte region and returns the exact number of bytes written. To append to a storage key, pass the writable region immediately after its prefix. The digest, output and returned length must occupy disjoint storage. Insufficient output space and invalid inputs return failure before changing the output or length.

CIDv1 writes the version, codec, multihash code, digest length, and digest. The integers use unsigned LEB128. Codec and hash code span the full unsigned 64-bit range, and the digest can contain zero through 64 bytes. The largest frame occupies 86 bytes. CIDv0 requires DAG-PB (`0x70`), SHA2-256 (`0x12`), and 32 digest bytes. Its frame starts with `12 20` in hexadecimal and occupies 34 bytes.

For example, version 1, codec `0x80`, hash code `0x12` and digest `ab` produce `01 80 01 12 01 ab`. The checked writer consumes typed fields. Admission of a serialized CID belongs to the caller's parser.

From a Vive checkout with `nativeC` built, emit the C translation unit.

```sh
core/.lake/build/bin/nativeC export ports/defradb/cid_frame/encode.vive encode vive_cid_frame > cid-frame.c
```

[C declaration](cid_frame.h)
