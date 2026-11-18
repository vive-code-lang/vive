# Streaming SHA-256 for DefraDB block CIDs

Use this streaming digest for block hashing. The [block verification adapter](../block_verify/README.md) combines it with a claimed CID digest. Give each stream a 104-byte writable context. Call `sha256_start(context)`, feed any sequence of byte chunks with `sha256_update(context, input)`, and finish with `sha256_final(context, digest)`. Finalization consumes the context and writes a 32-byte big-endian digest. Start again to reuse it. The input, context and output spans must be disjoint. The implementation supports messages up to 2^61 − 1 bytes. The pending 64-byte block also holds the sixteen-word schedule.

DefraDB’s `generate_cid_from_bytes` hashes the original DAG-CBOR bytes. The caller wraps the digest in a SHA2-256 multihash and a CIDv1 with the DAG-CBOR codec. The same three procedures can hash any sequence of application bytes. [C signatures](sha256.h)

Build the stdin example from the repository root with `nativeC` already built.

```sh
out=$(mktemp -d)
src=ports/defradb/sha256
core/.lake/build/bin/nativeC export-many "$src/sha256.vive" "$out" \
    sha256_start vive_sha256_start sha256_update vive_sha256_update sha256_final vive_sha256_final
cc -std=c11 -O2 -Icore/runtime "$out"/*.c "$src/example.c" -o "$out/sha256-example"
printf abc | "$out/sha256-example"
```

The result is `ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad`.

### Using native compression

Use the same streaming procedures and imports for either build. Add these export
flags to select the [Vive SHA instructions](../../../core/std/native/sha256.vive) for complete
input blocks and final padding. The resulting C translation unit compiles on its own.

```sh
--use-module "$src/block.vive" "$src/native_block.vive" --trust-asm-module "$src/../../../core/std/native/sha256.vive"
```

On a machine without the requested instructions the checked rounds handle the
same input. Explicit `sha256_update_native` and `sha256_final_native` clients
import `native.vive` and grant the same `core/std/native/sha256.vive` module.
