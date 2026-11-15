# Genesis block identity

Use this component to derive the identity of a supported unsigned genesis block. The [genesis builder](../genesis_block/README.md) owns block construction. `genesis_identity` accepts the canonical, already serialized DAG-CBOR bytes of a DefraDB genesis block. It hashes those bytes with SHA-256 and frames the digest as CIDv1 with the DAG-CBOR codec and SHA2-256 multihash. It encodes the CID in lowercase unpadded base32, then uses those ASCII bytes as the UUIDv5 name in Defra’s namespace. It renders the document ID as `bae-` followed by the lowercase, hyphenated UUID. A document keeps its original ID as later blocks advance its head. [Checked procedure](identity.vive)

The [C interface](genesis_identity.h) requires three disjoint spans. The caller supplies the block, at least 136 writable scratch bytes, and at least 151 output bytes. A short scratch or output span leaves the entire output untouched. The first 151 output bytes contain the 36-byte CID, 59 bytes of CID text, 16 UUID bytes, and 40 bytes of DocID text. The text fields have fixed lengths and contain no terminator.

Build the native reader from the repository root with the Core compiler. The reader prints both binary fields in hex and both text fields as produced by Vive.

```sh
core/.lake/build/bin/nativeC export ports/defradb/genesis_identity/identity.vive \
  genesis_identity vive_genesis_identity > genesis_identity.c
cc -std=c11 -O2 -Icore/runtime genesis_identity.c \
  ports/defradb/genesis_identity/main.c -o genesis-id
./genesis-id genesis.cbor
```

The operation accepts the supplied bytes as its hash input. Serialization, block validation, choosing the genesis revision, and retrieving the stored document belong to the caller.
