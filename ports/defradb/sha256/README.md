# Streaming SHA-256 for DefraDB block CIDs

Give each stream a 104-byte writable context. Call `sha256_start(context)`, feed any sequence of byte chunks with `sha256_update(context, input)`, and finish with `sha256_final(context, digest)`. Finalization consumes the context and writes a 32-byte big-endian digest. Start again to reuse it. The input, context and output spans must be disjoint. The implementation supports messages up to 2^61 − 1 bytes. The pending 64-byte block also holds the sixteen-word schedule.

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

Applications that want SHA instructions can import `native.vive` and call
`sha256_update_native` and `sha256_final_native` after the usual start call. The checked
update passes complete, disjoint blocks to a private `nounwind noescape` C
provider. It handles partial blocks and count limits in Core and resumes the
portable update if the provider declines. The final call shares the checked padding and digest copy and offers the last
padded block to the provider. The provider uses the SHA extensions
enabled for an AArch64 build or detected on x86-64. It links into the
application with the system C compiler.

```sh
src=ports/defradb/sha256
core/.lake/build/bin/nativeC export-many "$src/native.vive" "$out" \
  sha256_update_native vive_sha256_update_native sha256_final_native vive_sha256_final_native \
  --trust-foreign-module "$src/native.vive"
cc -O3 -Icore/runtime -c "$out/vive_sha256_update_native.c" -o "$out/update-native.o"
cc -O3 -Icore/runtime -c "$out/vive_sha256_final_native.c" -o "$out/final-native.o"
cc -O3 -c "$src/native.c" -o "$out/sha-provider.o"
```
