# Genesis block identity

DefraDB derives a document’s permanent DocID from the bytes of its first composite block. The [identity procedure](identity.vive) hashes those bytes with SHA-256, wraps the digest in a DAG-CBOR CIDv1 and renders the CID as lowercase unpadded base32. The ASCII CID text becomes the name for a UUIDv5 in Defra’s namespace. Prefixing the lowercase, hyphenated UUID with `bae-` gives the DocID.

The caller selects the original composite and supplies its canonical serialized bytes. The procedure hashes the exact input, so hashing a later head derives a different identity. Later updates retain the DocID derived at creation. [Construct the genesis](../genesis_block/README.md) · [SHA-256](../sha256/README.md) · [UUIDv5 hashing](../sha1/README.md)

## Reproduce the ID from a block file

From the Vive repository root, [create and save the sample blocks](../genesis_block/README.md#create-a-two-field-document) through the end of “Save the blocks for inspection.” In the same shell, build the reader and pass the binary parent file.

```sh
src=ports/defradb/genesis_identity
out=$(mktemp -d)
core/.lake/build/bin/nativeC export "$src/identity.vive" genesis_identity vive_genesis_identity \
  > "$out/identity.c"
cc -std=c11 -O2 -Icore/runtime "$out/identity.c" "$src/main.c" -o "$out/genesis-id"
"$out/genesis-id" "$blocks/parent.cbor"
```

The reader prints `cid_bytes` and `uuid_bytes` in hex, plus `cid_text` and `docid_text`. The final line for the sample is `docid_text bae-03f1335f-0558-5c3d-8f5f-c688330cccc9`. To inspect your own genesis, substitute its binary file.

## Read the C result

Supply disjoint block, scratch and output spans to the [C entry](genesis_identity.h). It requires 136 scratch bytes and 151 output bytes. A short scratch or output span preserves the output. Both text fields have fixed lengths and omit a trailing NUL.

| Output offset | Length | Field |
| --- | --- | --- |
| 0 | 36 bytes | Binary CIDv1 |
| 36 | 59 bytes | CID text |
| 95 | 16 bytes | UUID bytes |
| 111 | 40 bytes | DocID text |
