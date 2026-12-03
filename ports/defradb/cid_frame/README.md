# Write a binary CID frame

[`encode`](encode.vive) serializes the fields of a typed Rust `Cid<64>`. For example, CIDv1 with codec `0x80`, hash code `0x12` and the single digest byte `ab` produces six bytes.

```text
01        80 01     12          01             ab
version   codec     hash code   digest length  digest
```

The codec takes two bytes because it uses unsigned LEB128. The hash code and digest length use the same encoding. This operation writes the supplied digest verbatim. [Read a serialized CID](../cid_parse/README.md) · [Verify a block against its CID](../block_verify/README.md)

| Version | Accepted fields | Frame length |
| --- | --- | --- |
| CIDv0 | DAG-PB (`0x70`), SHA2-256 (`0x12`), 32 digest bytes | 34 bytes, starting with `12 20` |
| CIDv1 | Any unsigned 64-bit codec and hash code, 0–64 digest bytes | Up to 86 bytes |

## Call the writer

Use `--cid-frame-core core` in the [Rust port](../integration.md#build-the-port) for binary block and head keys. `--dag-cbor-cid-core core` also uses the writer inside tagged block links. To compile just the C worker, run from the Vive repository root.

```sh
(cd core && lake build nativeC)
out=$(mktemp -d)
core/.lake/build/bin/nativeC export ports/defradb/cid_frame/encode.vive \
  encode vive_cid_frame > "$out/cid-frame.c"
cc -std=c11 -O2 -Icore/runtime -c "$out/cid-frame.c" -o "$out/cid-frame.o"
```

Use the [C declaration](cid_frame.h) with separate storage for the digest, destination and `written` word. To append to a key, pass the destination slice after its prefix. Success sets `written` to the frame length. Invalid fields or insufficient capacity leave both the destination and `written` intact.
